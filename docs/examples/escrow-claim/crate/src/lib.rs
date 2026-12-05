//! A recipient-claims-what-is-held escrow, written as a plain function so `prove` can check it.
//! Your Anchor handler loads the accounts, calls `escrow::claim`, writes `escrow` back and
//! transfers `paid` to the recipient. Only `claim` is proven; the handler and the transfer are not.

pub type Pubkey = [u8; 32];

pub mod escrow {
    use crate::Pubkey;

    #[derive(Clone, Copy)]
    pub struct Escrow {
        pub recipient: Pubkey,
        pub amount: u64,
        pub claimed: bool,
    }

    pub struct Claimed {
        pub escrow: Escrow,
        pub paid: u64,
    }

    pub enum ClaimError {
        AlreadyClaimed,
        NotRecipient,
    }

    pub fn claim(e: Escrow, signer: Pubkey) -> Result<Claimed, ClaimError> {
        if e.claimed {
            return Err(ClaimError::AlreadyClaimed);
        }
        if signer != e.recipient {
            return Err(ClaimError::NotRecipient);
        }
        Ok(Claimed {
            escrow: Escrow { recipient: e.recipient, amount: 0, claimed: true },
            paid: e.amount,
        })
    }
}
