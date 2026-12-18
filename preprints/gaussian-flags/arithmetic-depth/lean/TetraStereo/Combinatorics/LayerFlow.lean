import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Cost of transporting two disjoint high marks through one filtration layer.
The argument is independent of the base field and the sizes of the cuts. -/

namespace Graviterra.LayerFlow
noncomputable section
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Number of dimensions of U missing from W. -/
def miss (U W : Submodule K V) : ℕ := finrank K U - finrank K ↥(U ⊓ W)

theorem add_rank (U W : Submodule K V) :
    miss U W + finrank K W = finrank K ↥(U ⊔ W) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  have g := Submodule.finrank_mono (inf_le_left : U ⊓ W ≤ U)
  unfold miss
  omega

theorem mono {U W : Submodule K V} (h : U ≤ W) (A : Submodule K V) :
    miss U A ≤ miss W A := by
  have f := add_rank U A
  have g := add_rank W A
  have k := Submodule.finrank_mono (sup_le_sup h (le_refl A))
  omega

theorem anti {U W : Submodule K V} (h : U ≤ W) (A : Submodule K V) :
    miss A W ≤ miss A U := by
  exact Nat.sub_le_sub_left (Submodule.finrank_mono (inf_le_inf (le_refl A) h)) _

theorem join (A U W : Submodule K V) : miss (A ⊔ U) (A ⊔ W) ≤ miss U W := by
  have f := add_rank (A ⊔ U) (A ⊔ W)
  have g := add_rank U (A ⊔ W)
  have k := anti (le_sup_right : W ≤ A ⊔ W) U
  rw [show A ⊔ U ⊔ (A ⊔ W) = U ⊔ (A ⊔ W) by
    rw [sup_comm A U, sup_assoc, ← sup_assoc A A, sup_idem]] at f
  omega

theorem meet (A U W : Submodule K V) : miss (A ⊓ U) (A ⊓ W) ≤ miss U W := by
  have h := mono (inf_le_right : A ⊓ U ≤ U) W
  unfold miss at *
  rw [← inf_assoc, inf_eq_left.mpr inf_le_left]
  exact h

theorem triangle (U W Z : Submodule K V) : miss U Z ≤ miss U W + miss W Z := by
  have f := add_rank (Z ⊔ U) (Z ⊔ W)
  have g := add_rank W Z
  have j := add_rank U Z
  have k := join Z U W
  have l := Submodule.finrank_mono (le_sup_left : Z ⊔ U ≤ Z ⊔ U ⊔ (Z ⊔ W))
  rw [sup_comm W Z] at g
  rw [sup_comm U Z] at j
  omega

theorem change (U W X Y : Submodule K V) :
    miss U W ≤ miss X Y + miss U X + miss Y W := by
  have h := triangle U X W
  have k := triangle X Y W
  omega

/-- The two cuts are disjoint modulo N. Their image discrepancy modulo B,
plus the unmarked portion of the preceding layer, pays for the second cut. -/
theorem transport {J K' H N : Submodule K V} (B : Submodule K V)
    (hj : J ≤ H) (hk : K' ≤ H) (hd : K' ⊓ (J ⊔ N) ≤ N) :
    miss K' N ≤ miss K' (J ⊔ B) + miss (B ⊓ H) (J ⊔ N) := by
  have t := triangle K' (J ⊔ (B ⊓ H)) (J ⊔ N)
  have w := add_rank (J ⊔ (B ⊓ H)) (J ⊔ N)
  have z := add_rank (B ⊓ H) (J ⊔ N)
  rw [show J ⊔ (B ⊓ H) ⊔ (J ⊔ N) = (B ⊓ H) ⊔ (J ⊔ N) by
    rw [sup_comm J (B ⊓ H), sup_assoc, ← sup_assoc J J, sup_idem]] at w
  have e : K' ⊓ (J ⊔ (B ⊓ H)) = K' ⊓ (J ⊔ B) := by
    rw [← sup_inf_assoc_of_le B hj, ← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hk)]
  have d : K' ⊓ (J ⊔ N) = K' ⊓ N :=
    le_antisymm (le_inf inf_le_left hd) (inf_le_inf le_rfl le_sup_right)
  unfold miss at t ⊢
  rw [e, d] at t
  unfold miss at w z
  omega

/-- The layer inequality with independent replacements of each sum cut.
A and C are the two high marks on the current filtration step. H and N
delimit the common sum window. Hj,Nj and Hk,Nk are the comparable windows
for the two marked totals. B is the previous filtration step. -/
theorem window (A C B H N Hj Nj Hk Nk : Submodule K V)
    (hd : C ⊓ H ⊓ (A ⊓ H ⊔ N) ≤ N) :
    miss (C ⊓ Hk) Nk ≤
      miss (B ⊓ Hj) (B ⊓ (A ⊓ Hj) ⊔ Nj) + miss (C ⊓ Hk) (A ⊓ Hj ⊔ B) +
      miss Hk H + miss N Nk + miss H Hk + miss Hj H +
      miss H Hj + miss Hj H + miss Nj N := by
  have t := transport (J := A ⊓ H) (K' := C ⊓ H) (H := H) B inf_le_right inf_le_right hd
  have f := change (C ⊓ Hk) Nk (C ⊓ H) N
  have g := change (C ⊓ H) (A ⊓ H ⊔ B) (C ⊓ Hk) (A ⊓ Hj ⊔ B)
  have j := change (B ⊓ H) (A ⊓ H ⊔ N) (B ⊓ Hj) (B ⊓ (A ⊓ Hj) ⊔ Nj)
  have j' := mono (sup_le_sup (inf_le_right : B ⊓ (A ⊓ Hj) ≤ A ⊓ Hj)
      (le_refl Nj)) (A ⊓ H ⊔ N)
  have p := triangle (A ⊓ Hj ⊔ Nj) (A ⊓ Hj ⊔ N) (A ⊓ H ⊔ N)
  have q := join (A ⊓ Hj) Nj N
  have r := join N (A ⊓ Hj) (A ⊓ H)
  have s := join B (A ⊓ Hj) (A ⊓ H)
  rw [sup_comm N (A ⊓ Hj), sup_comm N (A ⊓ H)] at r
  rw [sup_comm B (A ⊓ Hj), sup_comm B (A ⊓ H)] at s
  have x := meet C Hk H
  have y := meet C H Hk
  have z := meet A Hj H
  have u := meet B H Hj
  omega

#print axioms window
end
end Graviterra.LayerFlow
