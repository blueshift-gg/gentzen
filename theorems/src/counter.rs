//! A counter shared by threads: no increment is lost, however the threads interleave.

use gentzen::concurrency::{
    interleave, schedule,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    thread,
};

/// Two threads each add one under a lock; no increment is lost in any interleaving.
#[gentzen::theorem(by = interleave)]
fn locked_counter_loses_nothing() {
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

/// Four threads each `fetch_add` three times; the total is exact under random schedules.
#[gentzen::theorem(by = schedule, runs = 500)]
fn atomic_counter_loses_nothing() {
    let count = Arc::new(AtomicUsize::new(0));
    let threads: Vec<_> = (0..4)
        .map(|_| {
            let count = count.clone();
            thread::spawn(move || {
                for _ in 0..3 {
                    count.fetch_add(1, Ordering::Relaxed);
                }
            })
        })
        .collect();
    threads.into_iter().for_each(|t| t.join().unwrap());
    assert_eq!(count.load(Ordering::Relaxed), 12);
}
