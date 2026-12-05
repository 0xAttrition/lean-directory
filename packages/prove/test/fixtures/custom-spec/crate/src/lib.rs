//! Fixture for `lean-solana prove --spec-file`: a function no Lean Directory spec family covers.

pub mod ledger {
    /// `balance - amount`, or `None` when the balance is short.
    pub fn debit(balance: u64, amount: u64) -> Option<u64> {
        if amount > balance {
            None
        } else {
            Some(balance - amount)
        }
    }
}
