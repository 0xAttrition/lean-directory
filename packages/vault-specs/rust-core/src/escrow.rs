//! Lean: `VaultSpecs.Escrow`.
use crate::Pubkey;

/// The maker locks `maker_deposit` and asks `taker_amount` in return; `taker_deposit` is what the
/// taker has already paid in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Escrow {
    pub maker: Pubkey,
    pub taker: Pubkey,
    pub maker_deposit: u64,
    pub taker_amount: u64,
    pub taker_deposit: u64,
    pub settled: bool,
    pub cancelled: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EscrowError {
    AlreadySettled,
    AlreadyCancelled,
    UnauthorizedTaker,
    UnauthorizedMaker,
    WrongPayment,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settled {
    pub escrow: Escrow,
    pub to_maker: u64,
    pub to_taker: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cancelled {
    pub escrow: Escrow,
    pub refund_to_maker: u64,
    pub refund_to_taker: u64,
}

/// The taker signs and pays `payment` in the same step; `taker_deposit + payment` must equal
/// `taker_amount`. The maker gets `taker_amount`, the taker gets the maker deposit.
/// Lean: `VaultSpecs.Escrow.settle`.
pub fn settle(e: Escrow, signer: Pubkey, payment: u64) -> Result<Settled, EscrowError> {
    if e.settled {
        return Err(EscrowError::AlreadySettled);
    }
    if e.cancelled {
        return Err(EscrowError::AlreadyCancelled);
    }
    if signer != e.taker {
        return Err(EscrowError::UnauthorizedTaker);
    }
    if e.taker_deposit.checked_add(payment) != Some(e.taker_amount) {
        return Err(EscrowError::WrongPayment);
    }
    Ok(Settled {
        escrow: Escrow { maker_deposit: 0, taker_deposit: 0, settled: true, ..e },
        to_maker: e.taker_amount,
        to_taker: e.maker_deposit,
    })
}

/// The maker cancels: the maker deposit goes back to the maker and any taker deposit to the taker.
/// Lean: `VaultSpecs.Escrow.cancel`.
pub fn cancel(e: Escrow, signer: Pubkey) -> Result<Cancelled, EscrowError> {
    if e.settled {
        return Err(EscrowError::AlreadySettled);
    }
    if e.cancelled {
        return Err(EscrowError::AlreadyCancelled);
    }
    if signer != e.maker {
        return Err(EscrowError::UnauthorizedMaker);
    }
    Ok(Cancelled {
        escrow: Escrow { maker_deposit: 0, taker_deposit: 0, cancelled: true, ..e },
        refund_to_maker: e.maker_deposit,
        refund_to_taker: e.taker_deposit,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    const M: Pubkey = [1; 32];
    const T: Pubkey = [2; 32];

    fn escrow() -> Escrow {
        Escrow { maker: M, taker: T, maker_deposit: 5, taker_amount: 8, taker_deposit: 3, settled: false, cancelled: false }
    }

    #[test]
    fn settle_needs_the_agreed_payment_and_swaps_once() {
        assert_eq!(settle(escrow(), T, 4), Err(EscrowError::WrongPayment));
        assert_eq!(settle(escrow(), T, 6), Err(EscrowError::WrongPayment));
        assert_eq!(settle(escrow(), T, u64::MAX), Err(EscrowError::WrongPayment));
        assert_eq!(settle(Escrow { taker_deposit: 0, ..escrow() }, T, 0), Err(EscrowError::WrongPayment));
        let s = settle(escrow(), T, 5).unwrap();
        assert_eq!((s.to_maker, s.to_taker), (8, 5));
        assert_eq!((s.escrow.maker_deposit, s.escrow.taker_deposit), (0, 0));
        assert_eq!(settle(s.escrow, T, 8), Err(EscrowError::AlreadySettled));
        assert_eq!(cancel(s.escrow, M), Err(EscrowError::AlreadySettled));
        assert_eq!(settle(escrow(), M, 5), Err(EscrowError::UnauthorizedTaker));
    }

    #[test]
    fn cancel_refunds_both_parties() {
        let c = cancel(escrow(), M).unwrap();
        assert_eq!((c.refund_to_maker, c.refund_to_taker), (5, 3));
        assert_eq!((c.escrow.maker_deposit, c.escrow.taker_deposit), (0, 0));
        assert_eq!(settle(c.escrow, T, 8), Err(EscrowError::AlreadyCancelled));
        assert_eq!(cancel(escrow(), T), Err(EscrowError::UnauthorizedMaker));
    }
}
