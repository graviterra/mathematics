import TetraStereo.Combinatorics.GeoActualPlane

/-!
# Occupied sites of a tetrahedral facet

The bits are ordered by the first coordinate, then the second.
The listed supports are sufficient to force a gain. Their sufficiency
is certified separately from the use of masks that avoid all of them.
-/
namespace Zakharov.Family.Tetra
open Finset Face
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 3}

def slot (j : ℕ) : ℕ × ℕ × ℕ :=
  [(0,0,3),(0,1,2),(0,2,1),(0,3,0),(1,0,2),(1,1,1),
   (1,2,0),(2,0,1),(2,1,0),(3,0,0)][j]?.getD (0,0,0)

def goodMasks : List ℕ :=
  [154,156,169,170,184,195,198,201,202,210,216,225,226,244,
   277,278,281,284,293,297,308,312,323,325,337,340,353,370,
   404,408,422,449,450,534,539,540,549,550,553,554,564,568,
   579,582,589,601,609,610,646,650,653,706,773,774,779,788,
   905]

def Good (mask : ℕ) : Prop := goodMasks.any (fun g => g &&& mask == g) = true

instance (mask : ℕ) : Decidable (Good mask) := by unfold Good; infer_instance

private theorem encode (t : Finset ℕ) :
    ∃ s : ℕ, ∀ i : ℕ, s.testBit i = true ↔ i ∈ t := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a t ha ih =>
    obtain ⟨s,h⟩ := ih
    refine ⟨2^a ||| s,fun i => ?_⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,h,mem_insert]
    rw [eq_comm (a:=a) (b:=i)]

private noncomputable def occupied (P : Tetra B) (a b c d : I) : Finset ℕ :=
  (range 10).filter fun j => ∃ i, (P.c i a).val = (slot j).1 ∧
    (P.c i b).val = (slot j).2.1 ∧ (P.c i c).val = (slot j).2.2 ∧ P.c i d = 0

noncomputable def faceMask (P : Tetra B) (a b c d : I) : ℕ :=
  (encode (P.occupied a b c d)).choose % 2^10

theorem faceMask_lt (P : Tetra B) (a b c d : I) : P.faceMask a b c d < 1024 :=
  Nat.mod_lt _ (by decide)

theorem faceMask_bit (P : Tetra B) (a b c d : I) {j : ℕ} (hj : j < 10) :
    (P.faceMask a b c d).testBit j = true ↔ ∃ i, (P.c i a).val = (slot j).1 ∧
      (P.c i b).val = (slot j).2.1 ∧ (P.c i c).val = (slot j).2.2 ∧ P.c i d = 0 := by
  unfold faceMask
  simp only [Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and]
  rw [(encode _).choose_spec]
  simp [occupied,hj]

assert_kernel_only faceMask_lt
assert_kernel_only faceMask_bit
end Zakharov.Family.Tetra
