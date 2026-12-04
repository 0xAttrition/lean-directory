import FeatureCrate.Funs
import ProveLib.TokenVault
open Aeneas Aeneas.Std Aeneas.Std.WP Result
-- u128 fee and share arithmetic needs more than the default 200000 heartbeats.
set_option maxHeartbeats 2000000

namespace ProveBridge
-- token-vault.withdraw: token_vault::withdraw
refines_token_vault_withdraw token_vault_withdraw_refines feature_crate.token_vault.withdraw :=
  by prove_refines [feature_crate.token_vault.withdraw] [VaultSpecs.TokenVault.withdraw, henc]

-- token-vault.deposit: token_vault::deposit
refines_token_vault_deposit token_vault_deposit_refines feature_crate.token_vault.deposit :=
  by prove_refines [feature_crate.token_vault.deposit] [VaultSpecs.TokenVault.deposit, henc]

end ProveBridge

