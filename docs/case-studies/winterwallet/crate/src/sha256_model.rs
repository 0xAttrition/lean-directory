//! Study stand-in for `solana_sha256_hasher` (Lean Directory, not upstream code).
//! `hash` and `hashv` are sealed in the proof run: the receipt states the contract that they return and never
//! panic. The bodies here are an input-sensitive mix (not SHA-256) so the differential tests can tell a model
//! that combines hashes in the wrong order from the original. The real hasher pulls in crates with build
//! scripts, which the prover refuses to run.
pub struct Hash([u8; 32]);

impl Hash {
    pub fn to_bytes(self) -> [u8; 32] {
        self.0
    }
}

pub fn hash(data: &[u8]) -> Hash {
    hashv(&[data])
}

pub fn hashv(parts: &[&[u8]]) -> Hash {
    let mut out = [0u8; 32];
    let mut lane = 0;
    while lane < 4 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ lane as u64;
        for p in parts {
            for &b in p.iter() {
                h ^= b as u64;
                h = h.wrapping_mul(0x0000_0100_0000_01b3);
            }
            h ^= 0xff;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        out[lane * 8..lane * 8 + 8].copy_from_slice(&h.to_le_bytes());
        lane += 1;
    }
    Hash(out)
}
