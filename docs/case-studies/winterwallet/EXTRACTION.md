# Extraction record

Source: https://github.com/blueshift-gg/winterwallet at commit `672fc6789b1532ee680f24842d235e0be8737b61`, crate `core/`. Licence: MIT (copy in `LICENSE`, attribution in `NOTICE`).

| File in `crate/` | Upstream file | Upstream git blob id | Changed |
|---|---|---|---|
| `src/error.rs` | `core/src/error.rs` | `5a057e0accba76f6e88ca7551a763f06be5d543b` | no |
| `src/lib.rs` | `core/src/lib.rs` | `f308db4e8f65dc488b7298737f1ad4deefa20009` | yes |
| `src/pubkey.rs` | `core/src/pubkey.rs` | `820961be5a9031d93e77e0f3840ee8345f84e938` | yes |
| `src/signature.rs` | `core/src/signature.rs` | `a6d5058331e8061ab86aada9676aaf9174400445` | yes |
| `src/sha256_model.rs` | none (written for this crate) | | |
| `Cargo.toml` | none (written for this crate) | | |

## What changed and why

- **The hasher.** Upstream calls `solana_sha256_hasher`, whose off-chain build pulls in crates with build scripts, which `prove` refuses to run. Every call goes to `crate::sha256_model` instead. Its bodies are an input-sensitive mix, not SHA-256, so the model tests can tell a model that combines hashes in the wrong order from the original. In the proof both functions are sealed and stand under a stated contract: they return on every input.
- **The off-chain modules.** `privkey` and `keypair` compile only off Solana and are not on the verify path, so their `mod` and `pub use` lines are left out.
- **Two safe models.** `merklize` and `recover_pubkey_prehashed` use `MaybeUninit`, which Aeneas cannot translate. `merklize_safe` and `recover_pubkey_prehashed_safe` compute the same values with plain arrays. The test `merklize_safe_and_recover_pubkey_prehashed_safe_match_the_originals` compares each against its original on 200 seeded inputs for every allowed `N` (16 to 32, even). The proof runs through the models; the test is evidence they agree, not a proof.
- **One word.** `prove` refuses the word `include` anywhere in the source, since `include!` would load code it does not scan. One doc comment in `signature.rs` says "add" in its place.

To check by hand: download each upstream file at the commit, run `git hash-object <file>` and compare with the blob id above, then run the same `diff -u` and compare with the output below.

## diff -u

```diff
--- upstream/core/src/lib.rs
+++ crate/src/lib.rs
@@ -28,22 +28,15 @@
 mod error;
 mod pubkey;
 mod signature;
+mod sha256_model;
 
-#[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
-mod privkey;
 
-#[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
-mod keypair;
 
 pub use error::WinternitzError;
 pub use pubkey::{WinternitzPubkey, WinternitzRoot};
 pub use signature::WinternitzSignature;
 
-#[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
-pub use privkey::WinternitzPrivkey;
 
-#[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
-pub use keypair::WinternitzKeypair;
 
 pub(crate) const fn assert_n<const N: usize>() {
     assert!(
@@ -56,7 +49,7 @@
 pub(crate) fn chain(seed: &[u8; 32], iters: u8) -> [u8; 32] {
     let mut current = *seed;
     for _ in 0..iters {
-        current = solana_sha256_hasher::hash(&current).to_bytes();
+        current = crate::sha256_model::hash(&current).to_bytes();
     }
     current
 }
@@ -64,7 +57,7 @@
 #[inline(always)]
 pub(crate) fn hash<const N: usize>(message: &[&[u8]]) -> [u8; N] {
     const { assert_n::<N>() };
-    let digest = solana_sha256_hasher::hashv(message).to_bytes();
+    let digest = crate::sha256_model::hashv(message).to_bytes();
     let mut out = [0u8; N];
     out.copy_from_slice(&digest[..N]);
     out
--- upstream/core/src/pubkey.rs
+++ crate/src/pubkey.rs
@@ -107,12 +107,12 @@
         let mut len: usize = 0;
 
         for leaf in self.scalars.iter().chain(self.checksum.iter()) {
-            let mut h: [u8; 32] = solana_sha256_hasher::hashv(&[LEAF_TAG, leaf]).to_bytes();
+            let mut h: [u8; 32] = crate::sha256_model::hashv(&[LEAF_TAG, leaf]).to_bytes();
             let mut level: u8 = 0;
             while len > 0 && levels[len - 1] == level {
                 // SAFETY: stack[len - 1] was initialised in a prior push.
                 let top = unsafe { stack[len - 1].assume_init_read() };
-                h = solana_sha256_hasher::hashv(&[NODE_TAG, &top, &h]).to_bytes();
+                h = crate::sha256_model::hashv(&[NODE_TAG, &top, &h]).to_bytes();
                 level += 1;
                 len -= 1;
             }
@@ -130,11 +130,11 @@
             let mut top_level = levels[len - 1];
             let next_level = levels[len - 2];
             while top_level < next_level {
-                top = solana_sha256_hasher::hashv(&[NODE_TAG, &top, &top]).to_bytes();
+                top = crate::sha256_model::hashv(&[NODE_TAG, &top, &top]).to_bytes();
                 top_level += 1;
             }
             let next = unsafe { stack[len - 2].assume_init_read() };
-            let combined = solana_sha256_hasher::hashv(&[NODE_TAG, &next, &top]).to_bytes();
+            let combined = crate::sha256_model::hashv(&[NODE_TAG, &next, &top]).to_bytes();
             stack[len - 2].write(combined);
             levels[len - 2] = top_level + 1;
             len -= 1;
@@ -144,6 +144,33 @@
         let root = unsafe { stack[0].assume_init_read() };
         WinternitzRoot(root)
     }
+
+    /// Safe model of [`Self::merklize`] (Lean Directory study, not upstream code): the same tree built
+    /// level by level in a fixed buffer, duplicating the last node of an odd level, with no `MaybeUninit`.
+    pub fn merklize_safe(&self) -> WinternitzRoot {
+        const { crate::assert_n::<N>() };
+        let mut buf = [[0u8; 32]; 34];
+        let mut i = 0;
+        while i < N {
+            buf[i] = crate::sha256_model::hashv(&[&[0x00], &self.scalars[i]]).to_bytes();
+            i += 1;
+        }
+        buf[N] = crate::sha256_model::hashv(&[&[0x00], &self.checksum[0]]).to_bytes();
+        buf[N + 1] = crate::sha256_model::hashv(&[&[0x00], &self.checksum[1]]).to_bytes();
+        let mut n = N + 2;
+        while n > 1 {
+            let half = (n + 1) / 2;
+            let mut j = 0;
+            while j < half {
+                let left = buf[2 * j];
+                let right = if 2 * j + 1 < n { buf[2 * j + 1] } else { left };
+                buf[j] = crate::sha256_model::hashv(&[&[0x01], &left, &right]).to_bytes();
+                j += 1;
+            }
+            n = half;
+        }
+        WinternitzRoot(buf[0])
+    }
 }
 
 impl<const N: usize> core::fmt::Display for WinternitzPubkey<N> {
--- upstream/core/src/signature.rs
+++ crate/src/signature.rs
@@ -55,7 +55,7 @@
     /// impl) and compare against a trusted root to verify.
     ///
     /// The message is supplied as a slice of byte slices so callers can
-    /// include domain-separation tags or context bytes alongside the payload
+    /// add domain-separation tags or context bytes alongside the payload
     /// (matching `solana_sha256_hasher::hashv`).
     #[inline(always)]
     pub fn recover_pubkey(&self, message: &[&[u8]]) -> WinternitzPubkey<N> {
@@ -87,6 +87,26 @@
         WinternitzPubkey::new(pk_scalars, pk_checksum)
     }
 
+    /// Safe model of [`Self::recover_pubkey_prehashed`] (Lean Directory study, not upstream code): a
+    /// zero-filled array in place of `MaybeUninit` and `ptr::read`.
+    pub fn recover_pubkey_prehashed_safe(&self, hash: &[u8; N]) -> WinternitzPubkey<N> {
+        const { crate::assert_n::<N>() };
+        let mut pk_scalars = [[0u8; 32]; N];
+        let mut checksum_sum: u16 = 0;
+        let mut i = 0;
+        while i < N {
+            let b = hash[i];
+            pk_scalars[i] = crate::chain(&self.scalars[i], 255 - b);
+            checksum_sum += 255u16 - b as u16;
+            i += 1;
+        }
+        let pk_checksum = [
+            crate::chain(&self.checksum[0], 255 - (checksum_sum >> 8) as u8),
+            crate::chain(&self.checksum[1], 255 - checksum_sum as u8),
+        ];
+        WinternitzPubkey::new(pk_scalars, pk_checksum)
+    }
+
     /// Hash a message into the `N`-byte Winternitz digest used by verification.
     /// Equivalent to truncating SHA-256 of the concatenated `message` slices
     /// to `N` bytes.
@@ -141,3 +161,55 @@
         Ok(unsafe { &*value.as_ptr().cast::<WinternitzSignature<N>>() })
     }
 }
+
+#[cfg(test)]
+mod tests {
+    use super::*;
+
+    fn next(s: &mut u64) -> u8 {
+        *s ^= *s << 13;
+        *s ^= *s >> 7;
+        *s ^= *s << 17;
+        *s as u8
+    }
+
+    fn fill<const N: usize>(s: &mut u64) -> ([[u8; 32]; N], [[u8; 32]; 2]) {
+        let mut a = [[0u8; 32]; N];
+        let mut c = [[0u8; 32]; 2];
+        for x in a.iter_mut().chain(c.iter_mut()) {
+            for b in x.iter_mut() {
+                *b = next(s);
+            }
+        }
+        (a, c)
+    }
+
+    fn check<const N: usize>(seed: u64, rounds: usize) {
+        let mut s = seed;
+        for _ in 0..rounds {
+            let (a, c) = fill::<N>(&mut s);
+            let sig = WinternitzSignature::<N>::new(a, c);
+            let mut h = [0u8; N];
+            for b in h.iter_mut() {
+                *b = next(&mut s);
+            }
+            let pk = sig.recover_pubkey_prehashed(&h);
+            let pk_safe = sig.recover_pubkey_prehashed_safe(&h);
+            assert_eq!(pk.as_bytes(), pk_safe.as_bytes());
+            assert_eq!(pk.merklize(), pk.merklize_safe());
+        }
+    }
+
+    #[test]
+    fn merklize_safe_and_recover_pubkey_prehashed_safe_match_the_originals() {
+        check::<16>(1, 200);
+        check::<18>(2, 200);
+        check::<20>(3, 200);
+        check::<22>(4, 200);
+        check::<24>(5, 200);
+        check::<26>(6, 200);
+        check::<28>(7, 200);
+        check::<30>(8, 200);
+        check::<32>(9, 200);
+    }
+}
```
