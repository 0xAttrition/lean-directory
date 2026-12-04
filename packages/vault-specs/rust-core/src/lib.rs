//! Pure state transitions for the VaultSpecs reference programs.
//!
//! Zero dependencies and no Solana types, so Charon and Aeneas can translate it to Lean 4 and
//! `lean-solana prove` can check each function against the matching `VaultSpecs` definition.
//! The Anchor programs in `../anchor` call these functions and only move lamports.
#![forbid(unsafe_code)]

pub mod escrow;
pub mod fee_splitter;
pub mod timelock_vault;
pub mod token_vault;

/// A 32-byte public key. The Anchor wrappers convert with `Pubkey::to_bytes`.
pub type Pubkey = [u8; 32];
