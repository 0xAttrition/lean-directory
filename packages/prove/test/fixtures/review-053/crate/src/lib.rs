// REVIEW-053 probe: fixed-bound loops and callee lemma reuse. `*_bad` functions panic on some input.
pub fn idx(w: [u64; 4]) -> u64 { let mut s: u64 = 0; for i in 0..4 { s = s.wrapping_add(w[i]); } s }
pub fn idx_bad(w: [u64; 4]) -> u64 { let mut s: u64 = 0; for i in 0..5 { s = s.wrapping_add(w[i]); } s }
pub fn rev_idx_bad(w: [u64; 4]) -> u64 { let mut s: u64 = 0; for i in (0..5).rev() { s = s.wrapping_add(w[i]); } s }
pub fn leaf(x: u64) -> u64 { x + 1 }
pub fn top_ok(x: u64) -> u64 { leaf(x / 2) }
pub fn top_bad(x: u64) -> u64 { leaf(x) }
