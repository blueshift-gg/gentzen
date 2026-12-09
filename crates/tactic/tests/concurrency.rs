use gentzen_core::{ThreadTactic, Verdict};
use gentzen_tactic::concurrency::{
    interleave, schedule,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    thread,
};

/// Two threads each read the counter, then write it back plus one: an increment can be lost.
fn racy_counter() {
    let count = Arc::new(AtomicUsize::new(0));
    let threads: Vec<_> = (0..2)
        .map(|_| {
            let count = count.clone();
            thread::spawn(move || {
                let seen = count.load(Ordering::SeqCst);
                count.store(seen + 1, Ordering::SeqCst);
            })
        })
        .collect();
    threads.into_iter().for_each(|t| t.join().unwrap());
    assert_eq!(count.load(Ordering::SeqCst), 2, "an increment was lost");
}

fn locked_counter() {
    let count = Arc::new(Mutex::new(0));
    let threads: Vec<_> = (0..2)
        .map(|_| {
            let count = count.clone();
            thread::spawn(move || *count.lock().unwrap() += 1)
        })
        .collect();
    threads.into_iter().for_each(|t| t.join().unwrap());
    assert_eq!(*count.lock().unwrap(), 2);
}

// Calls the tactics directly so these verdicts are not recorded in `cargo gentzen` reports.
#[test]
#[should_panic(expected = "an increment was lost")]
fn interleave_finds_the_lost_update() {
    interleave().check(racy_counter);
}

#[test]
#[should_panic(expected = "theorem refuted")]
fn schedule_finds_the_lost_update() {
    schedule().check(racy_counter);
}

#[test]
fn interleave_checks_every_schedule_of_a_lock() {
    assert!(
        matches!(interleave().check(locked_counter), Verdict::Interleaved { executions } if executions > 1)
    );
    assert!(matches!(
        interleave().executions(2).check(locked_counter),
        Verdict::Inconclusive { .. }
    ));
}
