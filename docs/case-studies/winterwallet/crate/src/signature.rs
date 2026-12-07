use core::mem::MaybeUninit;

use crate::{WinternitzError, WinternitzPubkey, WinternitzRoot};

/// Winternitz one-time signature: `N` message scalars and 2 checksum scalars,
/// each 32 bytes. Total size is `(N + 2) * 32` bytes.
///
/// Verify with [`Self::verify`] against a [`WinternitzRoot`] and the original
/// message. Verification reconstructs the corresponding pubkey by completing
/// each chain, merklizes, and compares to the supplied root.
#[repr(C)]
pub struct WinternitzSignature<const N: usize> {
    scalars: [[u8; 32]; N],
    checksum: [[u8; 32]; 2],
}

impl<const N: usize> WinternitzSignature<N> {
    /// Create a signature from `N * [u8;32]` scalars + 2 checksum scalars.
    pub fn new(scalars: [[u8; 32]; N], checksum: [[u8; 32]; 2]) -> Self {
        const { crate::assert_n::<N>() };
        Self { scalars, checksum }
    }

    /// Return the signature's `(N + 2) * 32` raw bytes (message scalars then
    /// checksum scalars), with no copy.
    pub fn as_bytes(&self) -> &[u8] {
        // SAFETY: #[repr(C)], all fields are [u8; _] with align 1, no padding.
        unsafe {
            core::slice::from_raw_parts(
                self as *const Self as *const u8,
                core::mem::size_of::<Self>(),
            )
        }
    }

    /// Verify this signature against a message and a stored root. Returns
    /// `true` if the signature is valid. The message is supplied as a slice
    /// of byte slices (matching `solana_sha256_hasher::hashv`), so callers
    /// can mix domain-separation tags or context bytes with the payload
    /// without an intermediate allocation.
    pub fn verify(&self, message: &[&[u8]], root: &WinternitzRoot) -> bool {
        self.recover_pubkey(message).merklize() == *root
    }

    /// Verify against a pre-hashed message digest. See [`Self::hash`] for the
    /// expected digest construction.
    #[inline(always)]
    pub fn verify_prehashed(&self, hash: &[u8; N], root: &WinternitzRoot) -> bool {
        self.recover_pubkey_prehashed(hash).merklize() == *root
    }

    /// Recover the [`WinternitzPubkey`] implied by this signature over the
    /// given message. No verification is performed — pair with
    /// [`WinternitzPubkey::merklize`] (or rely on the `Into<WinternitzRoot>`
    /// impl) and compare against a trusted root to verify.
    ///
    /// The message is supplied as a slice of byte slices so callers can
    /// add domain-separation tags or context bytes alongside the payload
    /// (matching `solana_sha256_hasher::hashv`).
    #[inline(always)]
    pub fn recover_pubkey(&self, message: &[&[u8]]) -> WinternitzPubkey<N> {
        const { crate::assert_n::<N>() };
        let h = crate::hash::<N>(message);
        self.recover_pubkey_prehashed(&h)
    }

    /// Recover the [`WinternitzPubkey`] from a pre-hashed message digest. See
    /// [`Self::hash`] for the expected digest construction.
    #[inline(always)]
    pub fn recover_pubkey_prehashed(&self, hash: &[u8; N]) -> WinternitzPubkey<N> {
        const { crate::assert_n::<N>() };
        let mut pk_scalars: [MaybeUninit<[u8; 32]>; N] = [const { MaybeUninit::uninit() }; N];
        let mut checksum_sum: u16 = 0;
        for i in 0..N {
            let b = hash[i];
            pk_scalars[i].write(crate::chain(&self.scalars[i], 255 - b));
            checksum_sum += 255u16 - b as u16;
        }
        let pk_checksum = [
            crate::chain(&self.checksum[0], 255 - (checksum_sum >> 8) as u8),
            crate::chain(&self.checksum[1], 255 - checksum_sum as u8),
        ];
        // SAFETY: the loop above wrote every slot of `pk_scalars`, and
        // `[MaybeUninit<T>; N]` has the same layout as `[T; N]`.
        let pk_scalars: [[u8; 32]; N] =
            unsafe { core::ptr::read(pk_scalars.as_ptr() as *const [[u8; 32]; N]) };
        WinternitzPubkey::new(pk_scalars, pk_checksum)
    }

    /// Safe model of [`Self::recover_pubkey_prehashed`] (Lean Directory study, not upstream code): a
    /// zero-filled array in place of `MaybeUninit` and `ptr::read`.
    pub fn recover_pubkey_prehashed_safe(&self, hash: &[u8; N]) -> WinternitzPubkey<N> {
        const { crate::assert_n::<N>() };
        let mut pk_scalars = [[0u8; 32]; N];
        let mut checksum_sum: u16 = 0;
        let mut i = 0;
        while i < N {
            let b = hash[i];
            pk_scalars[i] = crate::chain(&self.scalars[i], 255 - b);
            checksum_sum += 255u16 - b as u16;
            i += 1;
        }
        let pk_checksum = [
            crate::chain(&self.checksum[0], 255 - (checksum_sum >> 8) as u8),
            crate::chain(&self.checksum[1], 255 - checksum_sum as u8),
        ];
        WinternitzPubkey::new(pk_scalars, pk_checksum)
    }

    /// Hash a message into the `N`-byte Winternitz digest used by verification.
    /// Equivalent to truncating SHA-256 of the concatenated `message` slices
    /// to `N` bytes.
    #[inline(always)]
    pub fn hash(message: &[&[u8]]) -> [u8; N] {
        crate::hash::<N>(message)
    }
}

impl<const N: usize> core::fmt::Display for WinternitzSignature<N> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "0x")?;
        for s in self.scalars.iter().chain(self.checksum.iter()) {
            for b in s {
                write!(f, "{:02x}", b)?;
            }
        }
        Ok(())
    }
}

impl<const N: usize> core::fmt::Debug for WinternitzSignature<N> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        writeln!(f, "WinternitzSignature {{")?;
        for (i, s) in self.scalars.iter().enumerate() {
            write!(f, "  scalars[{}]  = 0x", i)?;
            for b in s {
                write!(f, "{:02x}", b)?;
            }
            writeln!(f)?;
        }
        for (i, s) in self.checksum.iter().enumerate() {
            write!(f, "  checksum[{}] = 0x", i)?;
            for b in s {
                write!(f, "{:02x}", b)?;
            }
            writeln!(f)?;
        }
        write!(f, "}}")
    }
}

impl<'a, const N: usize> TryFrom<&'a [u8]> for &'a WinternitzSignature<N> {
    type Error = WinternitzError;

    fn try_from(value: &'a [u8]) -> Result<Self, Self::Error> {
        const { crate::assert_n::<N>() };
        if value.len() != (N + 2) * 32 {
            return Err(WinternitzError::InvalidLength);
        }
        // SAFETY: length verified; alignment is 1; every bit pattern is valid.
        Ok(unsafe { &*value.as_ptr().cast::<WinternitzSignature<N>>() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn next(s: &mut u64) -> u8 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s as u8
    }

    fn fill<const N: usize>(s: &mut u64) -> ([[u8; 32]; N], [[u8; 32]; 2]) {
        let mut a = [[0u8; 32]; N];
        let mut c = [[0u8; 32]; 2];
        for x in a.iter_mut().chain(c.iter_mut()) {
            for b in x.iter_mut() {
                *b = next(s);
            }
        }
        (a, c)
    }

    fn check<const N: usize>(seed: u64, rounds: usize) {
        let mut s = seed;
        for _ in 0..rounds {
            let (a, c) = fill::<N>(&mut s);
            let sig = WinternitzSignature::<N>::new(a, c);
            let mut h = [0u8; N];
            for b in h.iter_mut() {
                *b = next(&mut s);
            }
            let pk = sig.recover_pubkey_prehashed(&h);
            let pk_safe = sig.recover_pubkey_prehashed_safe(&h);
            assert_eq!(pk.as_bytes(), pk_safe.as_bytes());
            assert_eq!(pk.merklize(), pk.merklize_safe());
        }
    }

    #[test]
    fn merklize_safe_and_recover_pubkey_prehashed_safe_match_the_originals() {
        check::<16>(1, 200);
        check::<18>(2, 200);
        check::<20>(3, 200);
        check::<22>(4, 200);
        check::<24>(5, 200);
        check::<26>(6, 200);
        check::<28>(7, 200);
        check::<30>(8, 200);
        check::<32>(9, 200);
    }
}
