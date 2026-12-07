//! Fixture for --seal, --assume-returns and --model.
pub mod key;

/// Sealed in the tests: a stand-in for a hasher the translator cannot read.
pub fn mix(x: u8) -> u8 {
    x.rotate_left(3) ^ 0x5a
}
