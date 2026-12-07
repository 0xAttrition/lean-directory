pub struct Key {
    pub bytes: [u8; 4],
}

impl Key {
    /// Unsafe original: reads through a raw pointer. A comment naming fn digest must not confuse the redirect.
    pub fn digest(&self, salt: u8) -> u8 {
        let p = self.bytes.as_ptr();
        let s = "fn digest { }";
        let mut acc = salt ^ (s.len() as u8);
        let mut i = 0;
        while i < 4 {
            acc = crate::mix(acc ^ unsafe { *p.add(i) });
            i += 1;
        }
        acc
    }

    /// Safe model of `digest`.
    pub fn digest_safe(&self, salt: u8) -> u8 {
        let mut acc = salt ^ 13;
        acc = crate::mix(acc ^ self.bytes[0]);
        acc = crate::mix(acc ^ self.bytes[1]);
        acc = crate::mix(acc ^ self.bytes[2]);
        crate::mix(acc ^ self.bytes[3])
    }

    pub fn new_key(b: u8) -> Key {
        Key { bytes: [b, b ^ 1, b ^ 2, b ^ 3] }
    }

    pub fn new_key_safe(b: u8) -> Key {
        Key { bytes: [b, b ^ 1, b ^ 2, b ^ 3] }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digest_safe_matches_digest() {
        for b in 0..=255u8 {
            let k = Key::new_key(b);
            for salt in [0u8, 7, 200] {
                assert_eq!(k.digest(salt), k.digest_safe(salt));
            }
        }
    }
}
