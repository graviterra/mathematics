import TetraStereo.Combinatorics.UniversalMolJointPack
import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Packing neither loses nor enlarges the field of the named values

The forward combination works even in an additive submonoid. The
reverse direction uses the polynomial decoders over the rationals.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell

variable {α : Type} {r : Choice.Record α} {x : α → ℝ} {t : ℝ}

theorem pack_mem (h : Choice.States r x) (ht : Represents (pack r).code t)
    (S : AddSubmonoid ℝ) (hx : ∀ i ∈ r.map Prod.fst, x i ∈ S) : t ∈ S := by
  induction r generalizing t with
  | nil =>
    rw [show t = 0 from ht.unique zeroCode_spec]
    exact S.zero_mem
  | cons a r ih =>
    obtain ⟨j,c⟩ := a
    have hs : Choice.States r x := fun a m => h a (List.mem_cons_of_mem _ m)
    classical
    obtain ⟨u,hu,_⟩ := pack_spec hs
    have hj : Represents c (x j) := h (j,c) List.mem_cons_self
    obtain ⟨v,⟨hv,_⟩,a,b,e⟩ := combine_spec hu hj
    have m := ih hs hu (fun i mi => hx i (List.mem_cons_of_mem _ mi))
    rw [ht.unique hv,e,← nsmul_eq_mul,← nsmul_eq_mul]
    exact S.add_mem (S.nsmul_mem m a) (S.nsmul_mem (hx j List.mem_cons_self) b)

theorem expr_mem (F : IntermediateField ℚ ℝ) (ht : t ∈ F) (e : Scalar) :
    e.eval (fun _ => t) ∈ F := by
  induction e with
  | var _ => exact ht
  | rat r => exact F.algebraMap_mem r
  | add _ _ m n => exact F.add_mem m n
  | sub _ _ m n => exact F.sub_mem m n
  | mul _ _ m n => exact F.mul_mem m n

theorem pack_field (h : Choice.States r x) (ht : Represents (pack r).code t)
    (F : IntermediateField ℚ ℝ) : t ∈ F ↔ ∀ i ∈ r.map Prod.fst, x i ∈ F := by
  classical
  constructor
  · intro m i hi
    obtain ⟨u,hu,g⟩ := pack_spec h
    rw [← g i hi,hu.unique ht]
    exact expr_mem F m _
  exact pack_mem h ht F.toSubfield.toSubring.toAddSubmonoid

assert_kernel_only pack_mem
assert_kernel_only expr_mem
assert_kernel_only pack_field
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
