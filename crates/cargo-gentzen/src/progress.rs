//! Terminal output: ANSI colors and a live ticker, both off when stdout is not a terminal or `NO_COLOR` is set.

use std::io::{BufRead, BufReader, IsTerminal, Read, Write};
// shortcut: a grandchild that inherits the pipes and outlives the child keeps `run` waiting for EOF.
use std::process::{Command, ExitStatus, Stdio};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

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

struct State {
    label: String,
    since: Instant,
    done: bool,
}

/// A spinner line with the current task and its elapsed time, redrawn in place.
pub struct Ticker {
    state: Arc<Mutex<State>>,
    thread: Option<JoinHandle<()>>,
}

const FRAMES: [&str; 10] = ["⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏"];
const MAX_LABEL: usize = 60;

impl Ticker {
    pub fn start(label: &str) -> Self {
        let state = Arc::new(Mutex::new(State {
            label: label.to_owned(),
            since: Instant::now(),
            done: false,
        }));
        if !live() {
            println!("  {label}…");
            return Self {
                state,
                thread: None,
            };
        }
        let shared = Arc::clone(&state);
        let thread = std::thread::spawn(move || {
            for frame in FRAMES.iter().cycle() {
                std::thread::sleep(Duration::from_millis(100));
                let state = shared
                    .lock()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                if state.done {
                    break;
                }
                // A line wider than the terminal wraps and `\x1b[2K` would leave stale rows behind.
                let label: String = state.label.chars().take(MAX_LABEL).collect();
                print!(
                    "\r\x1b[2K  {} {label} {}",
                    cyan(frame),
                    dim(&elapsed(state.since.elapsed()))
                );
                let _ = std::io::stdout().flush();
            }
        });
        Self {
            state,
            thread: Some(thread),
        }
    }

    /// Switches the spinner to a new task and restarts its timer (silent when not live).
    pub fn set(&self, label: &str) {
        let mut state = self.lock();
        (state.label, state.since) = (label.to_owned(), Instant::now());
    }

    /// Prints a finished line above the spinner.
    pub fn line(&self, text: &str) {
        let _state = self.lock();
        if live() {
            print!("\r\x1b[2K");
        }
        println!("{text}");
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, State> {
        self.state
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }
}

impl Drop for Ticker {
    fn drop(&mut self) {
        self.lock().done = true;
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
            print!("\r\x1b[2K");
            let _ = std::io::stdout().flush();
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
        eprint!("{}{}", self.stdout, self.stderr);
    }
}

/// Runs `cmd` under a ticker labelled `label`, handing each stdout line to `on_line` as it arrives.
pub fn run(label: &str, cmd: &mut Command, mut on_line: impl FnMut(&str, &Ticker)) -> Option<Run> {
    let started = Instant::now();
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .inspect_err(|err| eprintln!("cannot run {label}: {err}"))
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
                eprintln!("cannot read {label} output: {err}");
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    }
    let status = child
        .wait()
        .inspect_err(|err| eprintln!("cannot wait for {label}: {err}"))
        .ok()?;
    drop(ticker);
    Some(Run {
        status,
        stdout,
        stderr: stderr.join().unwrap_or_default(),
        took: started.elapsed(),
    })
}
