//! A token bucket rate limiter.

use gentzen::{Spec, check};

const CAPACITY: u8 = 3;
/// Bounds time so the model is finite.
const HORIZON: u8 = 6;

/// A token bucket rate limiter, refilled by one token per tick.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Bucket {
    tokens: u8,
    time: u8,
    sent: u8,
}

impl Bucket {
    fn tick(&mut self) -> Result<(), &'static str> {
        if self.time == HORIZON {
            return Err("past the horizon");
        }
        self.time += 1;
        self.tokens = (self.tokens + 1).min(CAPACITY);
        Ok(())
    }

    fn send(&mut self, n: u8) -> Result<(), &'static str> {
        self.tokens = self.tokens.checked_sub(n).ok_or("rate limited")?;
        self.sent += n;
        Ok(())
    }
}

/// A token bucket never lets through more than its capacity plus one message per tick.
#[gentzen::theorem(by = decide)]
fn token_bucket_limits_rate() -> Spec<Bucket> {
    let start = Bucket {
        tokens: CAPACITY,
        time: 0,
        sent: 0,
    };
    check(start)
        .action("tick", [()], |s, ()| s.tick())
        .action("send", [1, 2, 3], Bucket::send)
        .theorem("rate limited", |s| s.sent <= CAPACITY + s.time)
        .theorem("tokens within capacity", |s| s.tokens <= CAPACITY)
        .reachable("a full burst", |_, _, s| s.sent == CAPACITY && s.time == 0)
}
