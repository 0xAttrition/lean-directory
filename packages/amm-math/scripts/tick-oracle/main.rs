// Tick oracle: runs Raydium CLMM's own get_sqrt_price_at_tick and
// get_tick_at_sqrt_price to produce test/fixtures/tick-oracle.json.
//
// tick_math_6d7a0f82.rs is lines 11-192 of
// https://github.com/raydium-io/raydium-clmm/blob/6d7a0f82d2f293c553c69aaf943377367c6c4cc6/programs/amm/src/libraries/tick_math.rs
// copied byte for byte (sha256 e7fcd6a0ef685701dda484c2e5cc39c14205b5f2720e178414bfe9921f6e45d1).
// Only the imports are replaced, by the std-only shims below: `uint`'s U128
// (two u64 limbs, panicking multiply, shift and divide), anchor's `require!`
// and `Result`. No crates are fetched.
//
// Regenerate from packages/amm-math:
//   rustc -O --edition 2021 scripts/tick-oracle/main.rs -o <tmp>/tick-oracle
//   <tmp>/tick-oracle > test/fixtures/tick-oracle.json

use std::ops::{Div, Mul, Shr};

#[derive(Debug)]
#[allow(dead_code)]
pub enum ErrorCode {
    TickUpperOverflow,
    SqrtPriceX64,
}
type Result<T> = std::result::Result<T, ErrorCode>;
macro_rules! require {
    ($cond:expr, $err:expr) => {
        if !$cond {
            return Err($err);
        }
    };
}

/// `uint::construct_uint! { pub struct U128(2); }`: little-endian u64 limbs.
#[derive(Clone, Copy)]
struct U128([u64; 2]);
impl U128 {
    const MAX: U128 = U128([u64::MAX, u64::MAX]);
    fn v(self) -> u128 {
        ((self.0[1] as u128) << 64) | self.0[0] as u128
    }
    fn of(x: u128) -> U128 {
        U128([x as u64, (x >> 64) as u64])
    }
    fn as_u128(&self) -> u128 {
        self.v()
    }
}
impl Mul for U128 {
    type Output = U128;
    fn mul(self, o: U128) -> U128 {
        U128::of(self.v().checked_mul(o.v()).expect("arithmetic operation overflow"))
    }
}
impl Shr<U128> for U128 {
    type Output = U128;
    fn shr(self, o: U128) -> U128 {
        U128::of(self.v() >> o.v())
    }
}
impl Div for U128 {
    type Output = U128;
    fn div(self, o: U128) -> U128 {
        U128::of(self.v() / o.v())
    }
}

include!("tick_math_6d7a0f82.rs");

fn main() {
    let mut ticks: Vec<i32> = (MIN_TICK..=MAX_TICK).step_by(97).collect();
    ticks.extend([MIN_TICK, MIN_TICK + 1, MIN_TICK + 2, -1, 0, 1, MAX_TICK - 2, MAX_TICK - 1, MAX_TICK]);
    for k in 0..19 {
        let p = 1i32 << k;
        for t in [p - 1, p, p + 1] {
            ticks.extend([t, -t]);
        }
    }
    ticks.retain(|t| (MIN_TICK..=MAX_TICK).contains(t));
    ticks.sort();
    ticks.dedup();

    println!("{{");
    println!("  \"source\": \"raydium-io/raydium-clmm@6d7a0f82d2f293c553c69aaf943377367c6c4cc6 programs/amm/src/libraries/tick_math.rs\",");
    println!("  \"generator\": \"rustc -O --edition 2021 scripts/tick-oracle/main.rs -o <tmp>/tick-oracle && <tmp>/tick-oracle > test/fixtures/tick-oracle.json\",");
    println!("  \"columns\": [\"tick\", \"get_sqrt_price_at_tick(tick)\", \"get_tick_at_sqrt_price(price) or null\", \"get_tick_at_sqrt_price(price - 1) or null\"],");
    println!("  \"rows\": [");
    for (i, &t) in ticks.iter().enumerate() {
        let p = get_sqrt_price_at_tick(t).unwrap();
        let at = |x: u128| get_tick_at_sqrt_price(x).map(|v| v.to_string()).unwrap_or("null".into());
        let sep = if i + 1 < ticks.len() { "," } else { "" };
        println!("    [{}, \"{}\", {}, {}]{}", t, p, at(p), at(p - 1), sep);
    }
    println!("  ]");
    println!("}}");
}
