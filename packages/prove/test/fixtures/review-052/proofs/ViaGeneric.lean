import AllocProbe.Funs
import ProveLib.Common
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace UserProofs
theorem m_via_generic_refines : ∀ x0, _root_.alloc_probe.m.via_generic x0 ⦃ _ => _root_.True ⦄ := by
  intro x0
  unfold alloc_probe.m.via_generic alloc_probe.m.dup
  simp only [core.clone.CloneallocvecVec, alloc.vec.CloneVec.clone]
  have h := Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := x0.slice) (fun x _ => by first | rfl | simp [core.clone.CloneU64.clone] | simp [core.clone.CloneU64])
  apply spec_bind h
  intro s _
  simp [spec_ok]
end UserProofs
