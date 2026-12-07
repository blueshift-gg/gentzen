//! Terminal output: ANSI colors and a live ticker, both off when stdout is not a terminal or
//! `NO_COLOR` is set.

use std::{
    io::{BufRead, BufReader, IsTerminal, Read, Write},
    process::{Command, ExitStatus, Stdio},
    sync::{Mutex, MutexGuard, Once, OnceLock, PoisonError},
    time::{Duration, Instant},
};

/// Colors and animation: stdout is a capable terminal and `NO_COLOR` is unset or empty.
pub fn live() -> bool {
    static LIVE: OnceLock<bool> = OnceLock::new();
    *LIVE.get_or_init(|| {
        let no_color = std::env::var_os("NO_COLOR").is_some_and(|value| !value.is_empty());
        let dumb = std::env::var_os("TERM").is_some_and(|term| term == "dumb");
        std::io::stdout().is_terminal() && !no_color && !dumb
    })
}

fn paint(code: &str, text: &str) -> String {
    if live() {
        format!("\x1b[{code}m{text}\x1b[0m")
    } else {
        text.to_owned()
    }
}

pub fn green(text: &str) -> String {
    paint("32", text)
}
pub fn yellow(text: &str) -> String {
    paint("33", text)
}
pub fn blue(text: &str) -> String {
    paint("34", text)
}
pub fn red(text: &str) -> String {
    paint("31", text)
}
pub fn magenta(text: &str) -> String {
    paint("35", text)
}
pub fn cyan(text: &str) -> String {
    paint("36", text)
}
pub fn dim(text: &str) -> String {
    paint("2", text)
}
pub fn bold(text: &str) -> String {
    paint("1", text)
}

pub fn elapsed(duration: Duration) -> String {
    let secs = duration.as_secs();
    if secs >= 60 {
        format!("{}m {:02}s", secs / 60, secs % 60)
    } else {
        format!("{:.1}s", duration.as_secs_f64())
    }
}

/// One running task on the spinner line.
struct Task {
    id: u64,
    label: String,
    since: Instant,
}

/// Every running task, each on its own spinner line, kept as a block below all other output.
/// Its lock also orders that output, so a message from one thread never lands inside the block.
struct Board {
    tasks: Vec<Task>,
    next_id: u64,
    /// Lines of the block on screen, the cursor on the last; erased before printing.
    drawn: usize,
    /// Spinner frame, advanced by the renderer.
    frame: usize,
}

static BOARD: Mutex<Board> = Mutex::new(Board {
    tasks: Vec::new(),
    next_id: 0,
    drawn: 0,
    frame: 0,
});

static RENDERER: Once = Once::new();

fn board() -> MutexGuard<'static, Board> {
    BOARD.lock().unwrap_or_else(PoisonError::into_inner)
}

const FRAMES: [&str; 10] = ["⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏"];
/// A line wider than the terminal wraps, and erasing the block would leave stale rows behind.
const MAX_LABEL: usize = 60;
/// Task lines drawn; the rest are counted on one more line. Keeps the block within the screen,
/// where moving the cursor up still reaches its top.
const MAX_SHOWN: usize = 8;

impl Board {
    /// Erases the block so the next output starts where its first line was.
    fn clear(&mut self) {
        if self.drawn == 0 {
            return;
        }
        if self.drawn > 1 {
            print!("\x1b[{}A", self.drawn - 1);
        }
        print!("\r\x1b[J");
        let _ = std::io::stdout().flush();
        self.drawn = 0;
    }

    /// Redraws the block: one spinner line per task, its label and elapsed time.
    fn draw(&mut self) {
        if !live() {
            return;
        }
        self.clear();
        let frame = cyan(FRAMES[self.frame % FRAMES.len()]);
        let mut lines: Vec<String> = self
            .tasks
            .iter()
            .take(MAX_SHOWN)
            .map(|task| {
                let label: String = task.label.chars().take(MAX_LABEL).collect();
                format!("  {frame} {label} {}", dim(&elapsed(task.since.elapsed())))
            })
            .collect();
        if self.tasks.len() > MAX_SHOWN {
            let more = format!("+{} more", self.tasks.len() - MAX_SHOWN);
            lines.push(format!("    {}", dim(&more)));
        }
        // No newline after the last line: the cursor stays inside the block.
        print!("{}", lines.join("\n"));
        let _ = std::io::stdout().flush();
        self.drawn = lines.len();
    }
}

/// Prints `text` and a newline to stdout, above the spinners.
pub fn say(text: &str) {
    let mut board = board();
    board.clear();
    println!("{text}");
    board.draw();
}

/// Prints `text` as is to stderr, above the spinners.
pub fn say_err(text: &str) {
    let mut board = board();
    board.clear();
    eprint!("{text}");
    let _ = std::io::stderr().flush();
    board.draw();
}

/// A running task with its own spinner line and elapsed time; dropping it ends the task.
pub struct Ticker {
    id: u64,
}

/// Animates the spinners until the process exits.
fn draw_forever() {
    loop {
        std::thread::sleep(Duration::from_millis(100));
        let mut board = board();
        if !board.tasks.is_empty() {
            board.frame += 1;
            board.draw();
        }
    }
}

impl Ticker {
    pub fn start(label: &str) -> Self {
        let mut board = board();
        let id = board.next_id;
        board.next_id += 1;
        board.tasks.push(Task {
            id,
            label: label.to_owned(),
            since: Instant::now(),
        });
        if live() {
            RENDERER.call_once(|| drop(std::thread::spawn(draw_forever)));
            board.draw();
        } else {
            println!("  {label}…");
        }
        Self { id }
    }

    /// Switches this task to a new label and restarts its timer (silent when not live).
    pub fn set(&self, label: &str) {
        let mut board = board();
        if let Some(task) = board.tasks.iter_mut().find(|task| task.id == self.id) {
            (task.label, task.since) = (label.to_owned(), Instant::now());
        }
    }
}

impl Drop for Ticker {
    fn drop(&mut self) {
        let mut board = board();
        board.tasks.retain(|task| task.id != self.id);
        // Its line goes now; the others stay.
        if board.tasks.is_empty() {
            board.clear();
        } else {
            board.draw();
        }
    }
}

pub struct Run {
    pub status: ExitStatus,
    pub stdout: String,
    pub stderr: String,
    pub took: Duration,
}

impl Run {
    pub fn dump(&self) {
        say_err(&format!("{}{}", self.stdout, self.stderr));
    }
}

/// Runs `cmd` under a ticker labelled `label`, handing each stdout line to `on_line` as it arrives.
// shortcut: a grandchild that inherits the pipes and outlives the child keeps `run` waiting for
// EOF.
pub fn run(label: &str, cmd: &mut Command, mut on_line: impl FnMut(&str, &Ticker)) -> Option<Run> {
    let started = Instant::now();
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .inspect_err(|err| say_err(&format!("cannot run {label}: {err}\n")))
        .ok()?;
    let mut stderr_pipe = child.stderr.take().expect("stderr is piped");
    // Drain stderr on its own thread so a full pipe cannot block the child.
    let stderr = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = stderr_pipe.read_to_end(&mut bytes);
        String::from_utf8_lossy(&bytes).into_owned()
    });
    let ticker = Ticker::start(label);
    let mut reader = BufReader::new(child.stdout.take().expect("stdout is piped"));
    let (mut stdout, mut buf) = (String::new(), Vec::new());
    // shortcut: output is buffered whole in memory; stream to disk if huge test logs ever matter.
    loop {
        buf.clear();
        match reader.read_until(b'\n', &mut buf) {
            Ok(0) => break,
            // Lossy decoding: one non-UTF-8 line must not truncate the capture.
            Ok(_) => {
                let line = String::from_utf8_lossy(&buf);
                on_line(line.trim_end_matches('\n'), &ticker);
                stdout.push_str(&line);
            }
            Err(err) => {
                drop(ticker);
                say_err(&format!("cannot read {label} output: {err}\n"));
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    }
    let status = child
        .wait()
        .inspect_err(|err| say_err(&format!("cannot wait for {label}: {err}\n")))
        .ok()?;
    drop(ticker);
    Some(Run {
        status,
        stdout,
        stderr: stderr.join().unwrap_or_default(),
        took: started.elapsed(),
    })
}
