import TetraStereo.Combinatorics.PolarSquare
import Mathlib.LinearAlgebra.Projection

/-! The hypotheses here involve the actual high cuts, with no projections
or operator identities in the input. The common binary law has high mass k/n.
The signed splitting is used only in the form of subspace distributivity. -/

namespace Graviterra.PolarSquare.Binary

open Module LinearMap Submodule
noncomputable section

/-- Point masks 1,2,4,3,6,7,5 and functional masks 4,1,3,7,6,5,2. -/
abbrev On (p u : Fin 7) := p = u ∨ p = u+1 ∨ p = u+3

/-- The two pairs of points through 0 off line 0. -/
def p (i e : Bool) : Fin 7 :=
  if i then (if e then 5 else 4) else (if e then 6 else 2)

/-- The two pairs of functionals through dual point 0 off dual line 0. -/
def u (j f : Bool) : Fin 7 :=
  if j then (if f then 3 else 2) else (if f then 5 else 1)

theorem firstPairs : ∀ i e, ¬ On (p i e) 0 := by decide
theorem secondPairs : ∀ j f, ¬ On 0 (u j f) := by decide
theorem matchCol : ∀ i e, On (p i e) (u false e) := by decide
theorem matchRow : ∀ j f, On (p false f) (u j f) := by decide
theorem matchLast : ∀ e, On (p true e) (u true (!e)) := by decide
theorem pn : ∀ i e, p i e ≠ 0 := by decide
theorem un : ∀ i e, u i e ≠ 0 := by decide

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
local notation "S" => Submodule ℚ V

def Splits (A B W : S) : Prop := W ≤ (W ⊓ A) ⊔ (W ⊓ B)

theorem preserves {A B W : S} (h : IsCompl A B) (hs : Splits A B W)
    {z : V} (hz : z ∈ W) : h.projection z ∈ W := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hs hz)
  rw [map_add, (h.projection_eq_self_iff _).mpr ha.2,
      h.projection_apply_eq_zero_iff.mpr hb.2, add_zero]
  exact ha.1

theorem commute {A B C D : S} (h : IsCompl A B) (k : IsCompl C D)
    (hs : Splits A B C) (ht : Splits A B D) :
    h.projection * k.projection = k.projection * h.projection := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply, Module.End.mul_apply]
  have hz := k.projection_add_projection_eq_self x
  have hx := congrArg h.projection hz
  rw [map_add] at hx
  rw [← hx, map_add, (k.projection_eq_self_iff _).mpr
      (preserves h hs (k.projection_apply_mem _)),
      k.projection_apply_eq_zero_iff.mpr (preserves h ht (k.symm.projection_apply_mem _)),
      add_zero]

theorem commonImage {A B D : S} (h : IsCompl A B) (k : IsCompl A D) :
    h.projection * k.projection = k.projection :=
  LinearMap.ext fun _ => (h.projection_eq_self_iff _).mpr (k.projection_apply_mem _)

theorem commonKernel {A B C : S} (h : IsCompl A B) (k : IsCompl C B) :
    h.projection * k.projection = h.projection := by
  apply LinearMap.ext
  intro z
  have hx := congrArg h.projection (k.projection_add_projection_eq_self z)
  rw [map_add, h.projection_apply_eq_zero_iff.mpr (k.symm.projection_apply_mem _),
    add_zero] at hx
  exact hx

theorem oppRange {A B : S} (h : IsCompl A B) :
    LinearMap.range (1-h.projection) = B := by
  have h' : 1-h.projection = h.symm.projection :=
    LinearMap.ext fun z => (h.projection_eq_self_sub_projection z).symm
  rw [h', h.symm.projection_range]

variable [FiniteDimensional ℚ V]

structure Data (V : Type*) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] where
  U : Fin 7 → Submodule ℚ V
  K : Fin 7 → Submodule ℚ V
  k : ℕ
  pos : 0 < k
  small : k < finrank ℚ V
  high : ∀ i, finrank ℚ (U i) = k
  low : ∀ i, finrank ℚ (K i) = finrank ℚ V - k
  indep : ∀ i j, i ≠ j → finrank ℚ V * finrank ℚ (U i ⊓ U j : Submodule ℚ V) = k*k
  dualIndep : ∀ i j, i ≠ j →
    finrank ℚ V * finrank ℚ (K i ⊓ K j : Submodule ℚ V) =
      (finrank ℚ V - k)*(finrank ℚ V - k)
  opposite : ∀ i j, ¬ On i j → IsCompl (U i) (K j)
  frame : ∀ a b c d, ¬ On a b → ¬ On c d → On a d → On c b →
    Splits (U a) (K b) (U c) ∧ Splits (U a) (K b) (K d)

namespace Data

variable (M : Data V)

def cx (j f : Bool) := M.opposite 0 (u j f) (secondPairs j f)
def cy (i e : Bool) := M.opposite (p i e) 0 (firstPairs i e)

theorem edge (i e j f : Bool) (h : On (p i e) (u j f)) :
    (M.cx j f).projection * (M.cy i e).projection =
      (M.cy i e).projection * (M.cx j f).projection := by
  have hs := M.frame _ _ _ _ (secondPairs j f) (firstPairs i e) (Or.inl rfl) h
  exact commute _ _ hs.1 hs.2

def cuts : Cuts V where
  x j f := (M.cx j f).projection
  y i e := (M.cy i e).projection
  commonImage _ _ _ _ := commonImage _ _
  commonKernel _ _ _ _ := commonKernel _ _
  firstCol i e := M.edge _ _ _ _ (matchCol i e)
  firstRow j f := M.edge _ _ _ _ (matchRow j f)
  finalCell e := M.edge _ _ _ _ (matchLast e)

theorem imX (j f : Bool) : LinearMap.range (1-M.cuts.x j f) = M.K (u j f) :=
  oppRange (M.cx j f)

theorem imY (i e : Bool) : LinearMap.range (M.cuts.y i e) = M.U (p i e) :=
  (M.cy i e).projection_range

theorem imP : LinearMap.range M.cuts.P = M.U 0 :=
  (M.cx false false).projection_range

theorem imQ : LinearMap.range M.cuts.Q = M.K 0 := oppRange (M.cy false false)

theorem equalDims (A B R : S) (ha : finrank ℚ A = finrank ℚ B)
    (hb : finrank ℚ V * finrank ℚ (A ⊓ R : S) = finrank ℚ V * finrank ℚ (B ⊓ R : S))
    (hn : 0 < finrank ℚ V) :
    finrank ℚ (A ⊓ R : S) = finrank ℚ (B ⊓ R : S) ∧
    finrank ℚ (R ⊔ A : S) = finrank ℚ (R ⊔ B : S) := by
  have h₁ := Nat.eq_of_mul_eq_mul_left hn hb
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq A R
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq B R
  rw [sup_comm] at h₂ h₃
  exact ⟨h₁, by omega⟩

theorem equalRow (i : Bool) :
    equalCounts (M.cuts.y i false) (M.cuts.y i true) M.cuts.P := by
  unfold equalCounts topCut midCut
  rw [M.imY, M.imY, M.imP]
  exact equalDims _ _ _ ((M.high _).trans (M.high _).symm)
    ((M.indep _ _ (pn i false)).trans (M.indep _ _ (pn i true)).symm) (M.pos.trans M.small)

theorem equalCol (j : Bool) :
    equalCounts (1-M.cuts.x j false) (1-M.cuts.x j true) M.cuts.Q := by
  unfold equalCounts topCut midCut
  rw [M.imX, M.imX, M.imQ]
  exact equalDims _ _ _ ((M.low _).trans (M.low _).symm)
    ((M.dualIndep _ _ (un j false)).trans (M.dualIndep _ _ (un j true)).symm)
    (M.pos.trans M.small)

theorem mass : finrank ℚ V * M.cuts.mass = M.k * (finrank ℚ V - M.k) := by
  unfold Cuts.mass rk
  rw [M.imY, M.imY, M.high, Nat.mul_sub, M.indep _ _ (by decide), Nat.mul_sub,
    Nat.mul_comm (finrank ℚ V) M.k]

theorem massPos : 0 < M.cuts.mass := by
  have h : 0 < finrank ℚ V * M.cuts.mass := by
    rw [M.mass]
    exact Nat.mul_pos M.pos (Nat.sub_pos_of_lt M.small)
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero] at h
  exact Nat.lt_irrefl 0 h

/-- Rank pairing directly in the input lattice on the two nonzero count cuts. -/
def pairing (A B R : S) : ℚ :=
  dimQ ((A ⊓ R) ⊓ (B ⊓ R)) + dimQ ((A ⊓ R) ⊓ (R ⊔ B)) +
  dimQ ((R ⊔ A) ⊓ (B ⊓ R)) + dimQ ((R ⊔ A) ⊓ (R ⊔ B))

/-- Squared count discrepancy times n/(k(n-k)). -/
def distance (A B R : S) (k : ℕ) : ℚ :=
  (finrank ℚ V : ℚ) * (pairing A A R + pairing B B R - 2 * pairing A B R) /
    (↑(k * (finrank ℚ V - k)) : ℚ)

theorem cost_image (A B P : Module.End ℚ V) :
    cost A B P M.cuts.mass =
    distance (LinearMap.range A) (LinearMap.range B) (LinearMap.range P) M.k := by
  have hn : (finrank ℚ V : ℚ) ≠ 0 := by
    exact_mod_cast (M.pos.trans M.small).ne'
  unfold distance
  rw [← M.mass, Nat.cast_mul, mul_div_mul_left _ _ hn]
  rfl

/-- The two positive and two negative squared distances in the original cuts.
The cyclic representative r = u = 0 costs no generality under a change of basis. -/
theorem frameSum :
    2 ≤ distance (M.U 2) (M.U 6) (M.U 0) M.k +
        distance (M.U 4) (M.U 5) (M.U 0) M.k +
       (distance (M.K 1) (M.K 5) (M.K 0) M.k +
        distance (M.K 2) (M.K 3) (M.K 0) M.k) := by
  have h := M.cuts.two M.massPos M.equalRow M.equalCol
  simp only [M.cost_image, M.imX, M.imY, M.imP, M.imQ] at h
  exact h

#print axioms frameSum
end Data
end
end Graviterra.PolarSquare.Binary
