/- Author spec for winterwallet-core (blueshift-gg/winterwallet @672fc678, Lean Directory study copy).
Both verify entry points return, with no panic and no endless loop, for every N the crate compiles with.
Rust evaluates `const { assert_n::<N>() }` at compile time and rejects any other N; the translation checks
it at run time, so the statement takes it as a hypothesis. Nothing is stated about the value returned. -/
import WinterwalletCore.Funs
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace CustomSpec

def verify_prehashed_spec : Prop :=
  ∀ (N : Std.Usize) (sig : winterwallet_core.signature.WinternitzSignature N) (hash : Std.Array Std.U8 N)
    (root : winterwallet_core.pubkey.WinternitzRoot),
    winterwallet_core.assert_n N = ok () →
    winterwallet_core.signature.WinternitzSignature.verify_prehashed sig hash root ⦃ _ => True ⦄

def verify_spec : Prop :=
  ∀ (N : Std.Usize) (sig : winterwallet_core.signature.WinternitzSignature N) (message : Slice (Slice Std.U8))
    (root : winterwallet_core.pubkey.WinternitzRoot),
    winterwallet_core.assert_n N = ok () →
    winterwallet_core.signature.WinternitzSignature.verify sig message root ⦃ _ => True ⦄

end CustomSpec
