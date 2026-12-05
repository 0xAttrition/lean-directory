//! Fixture for `--spec no-panic=...`: one function that cannot panic and one that can.

pub mod ledger {
    /// Never panics: the subtraction is guarded.
    pub fn debit_checked(balance: u64, amount: u64) -> Option<u64> {
        if amount > balance {
            None
        } else {
            Some(balance - amount)
        }
    }

    /// Panics (overflow) when `amount > balance`.
    pub fn debit_unchecked(balance: u64, amount: u64) -> u64 {
        balance - amount
    }

    /// No arguments.
    pub fn zero() -> u64 {
        0
    }
}
