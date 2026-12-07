use std::num::TryFromIntError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorCode {
    DivideByZero,
    LiquidityOverflow,
    LiquidityTooHigh,
    LiquidityUnderflow,
    MulDivOverflow,
    MultiplicationOverflow,
    MultiplicationShiftRightOverflow,
    NumberCastError,
    NumberDownCastError,
    SqrtPriceOutOfBounds,
    TokenMaxExceeded,
    TokenMinSubceeded,
}

// As upstream errors.rs.
impl From<TryFromIntError> for ErrorCode {
    fn from(_: TryFromIntError) -> Self {
        ErrorCode::NumberCastError
    }
}
