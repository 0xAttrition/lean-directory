//! Checked multiply-divide helper shared by the workspace's logic crates.
#![forbid(unsafe_code)]

/// `floor(a * b / d)`; `None` on zero divisor, `u128` overflow, or a result above `u64::MAX`.
/// Lean: `ShareMath.mulDivFloorChecked`.
pub fn mul_div_floor(a: u128, b: u128, d: u128) -> Option<u64> {
    if d == 0 {
        return None;
    }
    let p = a.checked_mul(b)?;
    u64::try_from(p / d).ok()
}
