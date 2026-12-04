//! Vault share conversion with virtual offsets and vault-favouring rounding.
//!
//! Mirrors `ShareMath.MulDiv` and `ShareMath.Conversion` (Lean). Inputs are `u64`; every product is
//! computed in `u128` with checked arithmetic, and results are narrowed back to `u64`. The Lean model uses
//! unbounded `Nat`, so this crate can only reject more (on overflow), never return a different value:
//! whenever a function here returns `Ok`/`Some`, the value equals the Lean definition's value.
//! That correspondence is tested, not kernel-proven, until it is checked with `lean-solana prove`.

#![forbid(unsafe_code)]

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vault {
    pub total_assets: u64,
    pub total_shares: u64,
    /// Virtual assets (Lean `vAssets`). Must be > 0.
    pub v_assets: u64,
    /// Virtual shares (Lean `vShares`). Must be > 0.
    pub v_shares: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShareMathError {
    /// Arithmetic overflowed `u128`, or a result did not fit `u64`, or the divisor was 0.
    MathOverflow,
    /// The deposit would mint 0 shares (`ShareMath.zero_share_deposit_rejected`).
    ZeroShares,
    /// Withdraw or redeem asked for more assets than the vault holds.
    InsufficientAssets,
    /// Withdraw or redeem would burn more shares than exist.
    InsufficientShares,
}

/// `floor(a * b / d)`; `None` on zero divisor, `u128` overflow, or a result above `u64::MAX`.
/// Lean: `ShareMath.mulDivFloorChecked`.
pub fn mul_div_floor(a: u128, b: u128, d: u128) -> Option<u64> {
    if d == 0 {
        return None;
    }
    let p = a.checked_mul(b)?;
    u64::try_from(p / d).ok()
}

/// `ceil(a * b / d)` as `(a * b + (d - 1)) / d`; `None` on zero divisor, `u128` overflow, or a result above `u64::MAX`.
/// Lean: `ShareMath.mulDivCeilChecked`.
pub fn mul_div_ceil(a: u128, b: u128, d: u128) -> Option<u64> {
    if d == 0 {
        return None;
    }
    let p = a.checked_mul(b)?.checked_add(d - 1)?;
    u64::try_from(p / d).ok()
}

fn va(v: &Vault) -> u128 {
    v.total_assets as u128 + v.v_assets as u128
}

fn vs(v: &Vault) -> u128 {
    v.total_shares as u128 + v.v_shares as u128
}

/// Shares minted for `assets` (floor). Lean: `ShareMath.previewDeposit`.
pub fn preview_deposit(v: &Vault, assets: u64) -> Option<u64> {
    mul_div_floor(assets as u128, vs(v), va(v))
}

/// Assets charged to mint `shares` (ceiling). Lean: `ShareMath.previewMint`.
pub fn preview_mint(v: &Vault, shares: u64) -> Option<u64> {
    mul_div_ceil(shares as u128, va(v), vs(v))
}

/// Shares burned to withdraw `assets` (ceiling). Lean: `ShareMath.previewWithdraw`.
pub fn preview_withdraw(v: &Vault, assets: u64) -> Option<u64> {
    mul_div_ceil(assets as u128, vs(v), va(v))
}

/// Assets paid for redeeming `shares` (floor). Lean: `ShareMath.previewRedeem`.
pub fn preview_redeem(v: &Vault, shares: u64) -> Option<u64> {
    mul_div_floor(shares as u128, va(v), vs(v))
}

use ShareMathError::*;

/// Deposit `assets`, returning the new vault and shares minted. Rejects 0-share deposits.
/// Lean: `ShareMath.deposit`.
// @lean-theorem ShareMath.zero_share_deposit_rejected
// @lean-theorem ShareMath.deposit_share_price_nondecreasing
pub fn deposit(v: &Vault, assets: u64) -> Result<(Vault, u64), ShareMathError> {
    let shares = preview_deposit(v, assets).ok_or(MathOverflow)?;
    if shares == 0 {
        return Err(ZeroShares);
    }
    let next = Vault {
        total_assets: v.total_assets.checked_add(assets).ok_or(MathOverflow)?,
        total_shares: v.total_shares.checked_add(shares).ok_or(MathOverflow)?,
        ..*v
    };
    Ok((next, shares))
}

/// Mint exactly `shares`, returning the new vault and assets charged. Lean: `ShareMath.mint`.
// @lean-theorem ShareMath.mint_share_price_nondecreasing
pub fn mint(v: &Vault, shares: u64) -> Result<(Vault, u64), ShareMathError> {
    let assets = preview_mint(v, shares).ok_or(MathOverflow)?;
    let next = Vault {
        total_assets: v.total_assets.checked_add(assets).ok_or(MathOverflow)?,
        total_shares: v.total_shares.checked_add(shares).ok_or(MathOverflow)?,
        ..*v
    };
    Ok((next, assets))
}

/// Withdraw exactly `assets`, returning the new vault and shares burned. Lean: `ShareMath.withdraw`.
// @lean-theorem ShareMath.withdraw_share_price_nondecreasing
pub fn withdraw(v: &Vault, assets: u64) -> Result<(Vault, u64), ShareMathError> {
    let shares = preview_withdraw(v, assets).ok_or(MathOverflow)?;
    if assets > v.total_assets {
        return Err(InsufficientAssets);
    }
    if shares > v.total_shares {
        return Err(InsufficientShares);
    }
    let next = Vault {
        total_assets: v.total_assets - assets,
        total_shares: v.total_shares - shares,
        ..*v
    };
    Ok((next, shares))
}

/// Redeem exactly `shares`, returning the new vault and assets paid. Lean: `ShareMath.redeem`.
// @lean-theorem ShareMath.redeem_share_price_nondecreasing
pub fn redeem(v: &Vault, shares: u64) -> Result<(Vault, u64), ShareMathError> {
    if shares > v.total_shares {
        return Err(InsufficientShares);
    }
    let assets = preview_redeem(v, shares).ok_or(MathOverflow)?;
    if assets > v.total_assets {
        return Err(InsufficientAssets);
    }
    let next = Vault {
        total_assets: v.total_assets - assets,
        total_shares: v.total_shares - shares,
        ..*v
    };
    Ok((next, assets))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vault(a: u64, s: u64, va: u64, vs: u64) -> Vault {
        Vault { total_assets: a, total_shares: s, v_assets: va, v_shares: vs }
    }

    fn donate(v: Vault, d: u64) -> Vault {
        Vault { total_assets: v.total_assets + d, ..v }
    }

    // Same worked values as the Lean `example`s in ShareMath/Inflation.lean and test/share-math.test.mjs.
    #[test]
    fn astra_six_victims_rejected() {
        let (v1, s0) = deposit(&vault(0, 0, 1, 1), 1).unwrap();
        assert_eq!((v1, s0), (vault(1, 1, 1, 1), 1));
        let v2 = donate(v1, 3);
        for _ in 0..6 {
            assert_eq!(deposit(&v2, 1), Err(ZeroShares));
        }
        assert_eq!(redeem(&v2, 1), Ok((vault(2, 0, 1, 1), 2)));
    }

    #[test]
    fn partial_rounding_gap_offset_one() {
        let (mut v, s0) = deposit(&vault(0, 0, 1, 1), 2).unwrap();
        v = donate(v, 1);
        for x in [2, 2, 3, 3] {
            let (n, s) = deposit(&v, x).unwrap();
            assert_eq!(s, 1);
            v = n;
        }
        assert_eq!(v, vault(13, 6, 1, 1));
        assert_eq!(redeem(&v, s0), Ok((vault(9, 4, 1, 1), 4)));
    }

    #[test]
    fn rounding_directions() {
        let v = vault(10, 1, 1, 1); // price 11/2
        assert_eq!(preview_deposit(&v, 1), Some(0)); // floor(2/11)
        assert_eq!(preview_mint(&v, 1), Some(6)); // ceil(11/2)
        assert_eq!(preview_withdraw(&v, 5), Some(1)); // ceil(10/11)
        assert_eq!(preview_redeem(&v, 1), Some(5)); // floor(11/2)
    }

    #[test]
    fn checked_bounds() {
        let m = u64::MAX as u128;
        assert_eq!(mul_div_floor(m, m, 1), None); // result does not fit u64
        assert_eq!(mul_div_floor(m, m, m), Some(u64::MAX));
        assert_eq!(mul_div_ceil(m, m, m), Some(u64::MAX));
        assert_eq!(mul_div_floor(1, 1, 0), None);
        assert_eq!(mul_div_floor(u128::MAX, 2, 1), None); // u128 overflow
        assert_eq!(mul_div_ceil(1 << 64, 1 << 63, 3), None); // 2^127 / 3 > u64::MAX
        assert_eq!(mul_div_ceil(7, 3, 2), Some(11));
        let full = vault(u64::MAX, u64::MAX, 1, 1);
        assert_eq!(deposit(&full, 1), Err(MathOverflow));
    }

    /// Every row of `test/vectors.txt` was computed by Lean (`#eval` over ShareMath).
    /// Previews must equal Lean's checked values exactly. For state changes:
    /// Lean `none` => Rust `Err`; Lean `some` whose preview overflowed or whose values exceed `u64`
    /// => Rust `Err(MathOverflow)`; any other Lean `some` => Rust `Ok` with the same values.
    #[test]
    fn lean_generated_vectors() {
        let src = include_str!("../../test/vectors.txt");
        let parse_opt = |s: &str| if s == "-" { None } else { Some(s.parse::<u128>().unwrap()) };
        let mut rows = 0;
        for line in src.lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
            let parts: Vec<&str> = line.split(" ; ").collect();
            assert_eq!(parts.len(), 6, "{line}");
            let inp: Vec<u64> = parts[0].split(' ').map(|x| x.parse().unwrap()).collect();
            let (n, v) = (inp[0], vault(inp[1], inp[2], inp[3], inp[4]));
            let previews: Vec<Option<u128>> = parts[1].split(' ').map(parse_opt).collect();
            let got = [preview_deposit(&v, n), preview_mint(&v, n), preview_withdraw(&v, n), preview_redeem(&v, n)];
            for (g, want) in got.iter().zip(&previews) {
                assert_eq!(g.map(|x| x as u128), *want, "preview mismatch: {line}");
            }
            let ops: [(Result<(Vault, u64), ShareMathError>, usize); 4] =
                [(deposit(&v, n), 0), (mint(&v, n), 1), (withdraw(&v, n), 2), (redeem(&v, n), 3)];
            for (i, (res, pi)) in ops.into_iter().enumerate() {
                let lean = parts[2 + i];
                if lean == "-" {
                    assert!(res.is_err(), "Lean rejected, Rust accepted: op {i} {line}");
                    continue;
                }
                // Lean Nat values can exceed u128; those cannot fit u64 either.
                let vals: Vec<u128> = lean.split(' ').map(|x| x.parse().unwrap_or(u128::MAX)).collect();
                let fits = vals.iter().all(|x| *x <= u64::MAX as u128) && previews[pi].is_some();
                if fits {
                    let (nv, x) = res.unwrap_or_else(|e| panic!("op {i} {e:?}: {line}"));
                    assert_eq!([nv.total_assets as u128, nv.total_shares as u128, x as u128], [vals[0], vals[1], vals[2]], "op {i}: {line}");
                } else {
                    assert_eq!(res, Err(MathOverflow), "op {i}: {line}");
                }
            }
            rows += 1;
        }
        assert!(rows > 400);
    }

    #[test]
    fn share_price_never_falls_on_sampled_ops() {
        // Cross-multiplied price check after each operation over a deterministic op stream.
        let mut v = vault(0, 0, 1, 1000);
        let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
        for _ in 0..5000 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let amt = seed % 10_000;
            let r = match seed % 5 {
                0 => deposit(&v, amt).map(|r| r.0),
                1 => mint(&v, amt).map(|r| r.0),
                2 => withdraw(&v, amt % (v.total_assets + 1)).map(|r| r.0),
                3 => redeem(&v, amt % (v.total_shares + 1)).map(|r| r.0),
                _ => Ok(donate(v, amt % 100)),
            };
            if let Ok(n) = r {
                assert!(va(&v) * vs(&n) <= va(&n) * vs(&v));
                v = n;
            }
        }
    }
}
