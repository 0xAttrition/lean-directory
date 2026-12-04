import FeatureCrate.Funs
import ProveLib.TokenVault
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace UserProofs
refines_token_vault_withdraw token_vault_withdraw_refines feature_crate.token_vault.withdraw :=
  by prove_refines [feature_crate.token_vault.withdraw] [VaultSpecs.TokenVault.withdraw, henc]
end UserProofs
