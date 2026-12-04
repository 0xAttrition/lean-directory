//! Lean: `VaultSpecs.Escrow`.
use crate::Pubkey;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Escrow {
    pub maker: Pubkey,
    pub taker: Pubkey,
    pub maker_deposit: u64,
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

/// Swap both deposits when the taker signs. Lean: `VaultSpecs.Escrow.settle`.
pub fn settle(e: Escrow, signer: Pubkey) -> Result<Settled, EscrowError> {
    if e.settled {
        return Err(EscrowError::AlreadySettled);
    }
    if e.cancelled {
        return Err(EscrowError::AlreadyCancelled);
    }
    if signer != e.taker {
        return Err(EscrowError::UnauthorizedTaker);
    }
    Ok(Settled {
        escrow: Escrow { maker_deposit: 0, taker_deposit: 0, settled: true, ..e },
        to_maker: e.taker_deposit,
        to_taker: e.maker_deposit,
    })
}

/// Refund the maker deposit when the maker signs. Lean: `VaultSpecs.Escrow.cancel`.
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
        escrow: Escrow { maker_deposit: 0, cancelled: true, ..e },
        refund_to_maker: e.maker_deposit,
        refund_to_taker: 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    const M: Pubkey = [1; 32];
    const T: Pubkey = [2; 32];

    fn escrow() -> Escrow {
        Escrow { maker: M, taker: T, maker_deposit: 5, taker_deposit: 8, settled: false, cancelled: false }
    }

    #[test]
    fn settle_swaps_once() {
        let s = settle(escrow(), T).unwrap();
        assert_eq!((s.to_maker, s.to_taker), (8, 5));
        assert_eq!(settle(s.escrow, T), Err(EscrowError::AlreadySettled));
        assert_eq!(cancel(s.escrow, M), Err(EscrowError::AlreadySettled));
        assert_eq!(settle(escrow(), M), Err(EscrowError::UnauthorizedTaker));
    }

    #[test]
    fn cancel_refunds_maker_only() {
        let c = cancel(escrow(), M).unwrap();
        assert_eq!((c.refund_to_maker, c.refund_to_taker, c.escrow.maker_deposit), (5, 0, 0));
        assert_eq!(settle(c.escrow, T), Err(EscrowError::AlreadyCancelled));
        assert_eq!(cancel(escrow(), T), Err(EscrowError::UnauthorizedMaker));
    }
}
