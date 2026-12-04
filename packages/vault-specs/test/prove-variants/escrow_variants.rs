//! Perturbed (`good_*`) and buggy (`bug_*`) copies of `escrow` for the prove tactic bar.
use crate::escrow::{Cancelled, Escrow, EscrowError, Settled};
use crate::Pubkey;

/// Signer checked first, state flags folded into one test, mutable copy.
pub fn good_settle_folded(e: Escrow, who: Pubkey) -> Result<Settled, EscrowError> {
    if who != e.taker {
        return Err(EscrowError::UnauthorizedTaker);
    }
    if e.settled || e.cancelled {
        return Err(EscrowError::AlreadySettled);
    }
    let mut next = e;
    next.maker_deposit = 0;
    next.taker_deposit = 0;
    next.settled = true;
    Ok(Settled { escrow: next, to_maker: e.taker_deposit, to_taker: e.maker_deposit })
}

/// Signer checked first, state flags folded, mutable copy.
pub fn good_cancel_signer_first(e: Escrow, signer: Pubkey) -> Result<Cancelled, EscrowError> {
    if signer != e.maker {
        return Err(EscrowError::UnauthorizedMaker);
    }
    if e.settled || e.cancelled {
        return Err(EscrowError::AlreadySettled);
    }
    let mut next = e;
    next.maker_deposit = 0;
    next.cancelled = true;
    Ok(Cancelled { escrow: next, refund_to_maker: e.maker_deposit, refund_to_taker: 0 })
}

/// BUG: no taker signature check, anyone can settle.
pub fn bug_settle_no_signer(e: Escrow, _signer: Pubkey) -> Result<Settled, EscrowError> {
    if e.settled || e.cancelled {
        return Err(EscrowError::AlreadySettled);
    }
    Ok(Settled {
        escrow: Escrow { maker_deposit: 0, taker_deposit: 0, settled: true, ..e },
        to_maker: e.taker_deposit,
        to_taker: e.maker_deposit,
    })
}

/// BUG: settled flag never checked, so a settled escrow can settle again.
pub fn bug_settle_twice(e: Escrow, signer: Pubkey) -> Result<Settled, EscrowError> {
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

/// BUG: cancel refunds the maker deposit to the taker.
pub fn bug_cancel_pays_taker(e: Escrow, signer: Pubkey) -> Result<Cancelled, EscrowError> {
    if e.settled || e.cancelled {
        return Err(EscrowError::AlreadySettled);
    }
    if signer != e.maker {
        return Err(EscrowError::UnauthorizedMaker);
    }
    Ok(Cancelled { escrow: Escrow { maker_deposit: 0, cancelled: true, ..e }, refund_to_maker: 0, refund_to_taker: e.maker_deposit })
}
