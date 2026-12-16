import TetraStereo.KernelOnly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Order.Minimal
import Mathlib.Tactic.Linarith

/-!
# Uniform positive weights for bounded integral affine tests

Keep the right side fixed and minimize the number of positive weights,
retaining a specified positive coordinate. A dependence of the remaining
columns would permit another step to the boundary. Extension to a basis
and an integer adjugate then give a uniform lower bound.
-/
namespace Zakharov.ShortWeights

open Matrix Finset

variable {ρ ι : Type*} [Fintype ι]

private noncomputable def supp (x : ι → ℝ) : Finset ι :=
  univ.filter fun i => 0 < x i

private theorem mem_supp {x : ι → ℝ} {j : ι} : j ∈ supp x ↔ 0 < x j := by
  simp [supp]

private theorem total {M : Matrix ρ ι ℝ} (one : ∃ i, ∀ j, M i j = 1)
    {d : ι → ℝ} (hd : M *ᵥ d = 0) : ∑ j, d j = 0 := by
  obtain ⟨i,hi⟩ := one
  simpa [mulVec, dotProduct, hi] using congrFun hd i

private theorem ker {M : Matrix ρ ι ℝ} {x : ι → ℝ}
    (h : ¬LinearIndepOn ℝ M.col (↑(supp x) : Set ι)) (a : ι) :
    ∃ d : ι → ℝ, M *ᵥ d = 0 ∧ d a ≤ 0 ∧
      (∀ j, d j ≠ 0 → 0 < x j) ∧ ∃ j, d j ≠ 0 := by
  classical
  obtain ⟨f,hf,i,hi,hn⟩ := not_linearIndepOn_finset_iff.mp h
  let d : ι → ℝ := fun j => if j ∈ supp x then f j else 0
  have hd : M *ᵥ d = 0 := by
    ext k
    have he := congrFun hf k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, Matrix.transpose_apply, Pi.zero_apply] at he
    simp only [mulVec, dotProduct, d, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter,
      univ_inter, Pi.zero_apply]
    simpa only [mul_comm] using he
  have hs : ∀ j, d j ≠ 0 → 0 < x j := by
    intro j hj
    by_contra h'
    exact hj (if_neg (mt mem_supp.mp h'))
  have hne : d i ≠ 0 := by simpa [d,hi] using hn
  by_cases ha : d a ≤ 0
  · exact ⟨d,hd,ha,hs,i,hne⟩
  · refine ⟨-d, by rw [mulVec_neg, hd, neg_zero], ?_, ?_, i, ?_⟩
    · simpa using (not_le.mp ha).le
    · intro j hj
      exact hs j (by simpa using hj)
    · simpa using hne

private theorem vertex (M : Matrix ρ ι ℝ) (θ : ι → ℝ)
    (one : ∃ i, ∀ j, M i j = 1) (pos : ∀ j, 0 < θ j) (a : ι) :
    ∃ x : ι → ℝ, M *ᵥ x = M *ᵥ θ ∧ (∀ j, 0 ≤ x j) ∧ 0 < x a ∧
      LinearIndepOn ℝ M.col (↑(supp x) : Set ι) := by
  classical
  let P := fun x : ι → ℝ => M *ᵥ x = M *ᵥ θ ∧ (∀ j, 0 ≤ x j) ∧ 0 < x a
  obtain ⟨x,⟨hx,hn,ha⟩,hmin⟩ := exists_minimalFor_of_wellFoundedLT P
    (fun x => (supp x).card) ⟨θ,rfl,fun j => (pos j).le,pos a⟩
  refine ⟨x,hx,hn,ha,?_⟩
  by_contra h
  obtain ⟨d,hd,ha',hs,i,hi⟩ := ker h a
  let U := univ.filter fun j => 0 < d j
  have hu : U.Nonempty := by
    by_contra hh
    have hle : ∀ j ∈ (univ : Finset ι), d j ≤ 0 :=
      fun j hj => le_of_not_gt (fun hgt => hh ⟨j,mem_filter.mpr ⟨hj,hgt⟩⟩)
    exact hi ((sum_eq_zero_iff_of_nonpos hle).mp (total one hd) i (mem_univ _))
  obtain ⟨k,hk,hkmin⟩ := exists_min_image U (fun j => x j / d j) hu
  have hk' := (mem_filter.mp hk).2
  let t := x k / d k
  have ht : 0 < t := div_pos (hs k hk'.ne') hk'
  let y := x - t • d
  have hy : P y := by
    refine ⟨by dsimp [y]; rw [mulVec_sub,mulVec_smul,hd,smul_zero,sub_zero,hx], ?_, ?_⟩
    · intro j
      change 0 ≤ x j - t * d j
      apply sub_nonneg.mpr
      by_cases hj : 0 < d j
      · exact (le_div_iff₀ hj).mp (hkmin j (mem_filter.mpr ⟨mem_univ _,hj⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hj)).trans (hn j)
    · exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ht.le ha') ha)
  have hsub : supp y ⊆ supp x := by
    intro j hj
    by_cases hj' : d j = 0
    · exact mem_supp.mpr (by simpa [y,hj'] using (mem_supp.mp hj))
    exact mem_supp.mpr (hs j hj')
  have hlt : (supp y).card < (supp x).card := by
    apply card_lt_card
    refine ⟨hsub,fun hh => ?_⟩
    have hky := mem_supp.mp (hh (mem_supp.mpr (hs k hk'.ne')))
    change 0 < x k - x k / d k * d k at hky
    rw [div_mul_cancel₀ _ hk'.ne',sub_self] at hky
    exact lt_irrefl _ hky
  exact hlt.not_ge (hmin hy hlt.le)

variable [Fintype ρ] [DecidableEq ρ]

private theorem basis {M : Matrix ρ ι ℝ} {x : ι → ℝ}
    (rank : Submodule.span ℝ (Set.range M.col) = ⊤)
    (hi : LinearIndepOn ℝ M.col (↑(supp x) : Set ι)) :
    ∃ c : ρ → ι, Function.Injective c ∧ (↑(supp x) : Set ι) ⊆ Set.range c ∧
      (M.submatrix id c).det ≠ 0 := by
  classical
  obtain ⟨b,_,hb,hspan,hb'⟩ := exists_linearIndepOn_extension hi (Set.subset_univ _)
  rw [Set.image_univ, Set.image_eq_range] at hspan
  let f : b → ρ → ℝ := fun j => M.col j.val
  have htop : Submodule.span ℝ (Set.range f) = ⊤ :=
    top_unique (rank.symm.le.trans (Submodule.span_le.mpr hspan))
  have hli : LinearIndependent ℝ f := hb'
  have hc : Fintype.card b = Fintype.card ρ := by
    have hh := linearIndependent_iff_card_eq_finrank_span.mp hli
    rwa [Set.finrank, htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hh
  let e : ρ ≃ b := Fintype.equivOfCardEq hc.symm
  let c : ρ → ι := fun j => (e j).val
  refine ⟨c, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · intro j hj
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hb hj⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_cols_iff_isUnit.mp
    exact hli.comp e e.injective

private theorem integral_step {B : Matrix ρ ρ ℤ} {x : ρ → ℝ} {b : ρ → ℤ}
    (hn : (B.map (Int.castRingHom ℝ)).det ≠ 0)
    (he : (B.map (Int.castRingHom ℝ)) *ᵥ x = fun i => (b i : ℝ))
    (j : ρ) (hp : 0 < x j) :
    1 ≤ (B.det.natAbs : ℝ) * x j := by
  let M := B.map (Int.castRingHom ℝ)
  let z := (B.updateCol j b).det
  have hz : (z : ℝ) = M.det * x j := by
    dsimp only [z]
    rw [Int.cast_det, map_updateCol]
    change (M.updateCol j (fun i => (b i : ℝ))).det = _
    rw [← he, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec]
    change ((M.adjugate * M) *ᵥ x) j = _
    rw [adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
  have hne : z ≠ 0 := by
    rintro h
    exact mul_ne_zero hn hp.ne' (by rw [← hz,h,Int.cast_zero])
  have h1 : 1 ≤ (z.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hne
  rw [Nat.cast_natAbs,Int.cast_abs,hz,abs_mul,abs_of_pos hp] at h1
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_det]
  exact h1

private theorem large (A : Matrix ρ ι ℤ) (θ : ι → ℝ) (E : ℕ)
    (one : ∃ i, ∀ j, A i j = 1)
    (rank : Submodule.span ℝ (Set.range (A.map (Int.castRingHom ℝ)).col) = ⊤)
    (minors : ∀ c : ρ → ι, (A.submatrix id c).det.natAbs ≤ E)
    (pos : ∀ j, 0 < θ j)
    (rhs : ∃ b : ρ → ℤ, (A.map (Int.castRingHom ℝ)).mulVec θ = fun i => (b i : ℝ))
    (a : ι) :
    ∃ x : ι → ℝ, (A.map (Int.castRingHom ℝ)) *ᵥ x =
      (A.map (Int.castRingHom ℝ)) *ᵥ θ ∧ (∀ j, 0 ≤ x j) ∧ 1 ≤ (E : ℝ) * x a := by
  let M := A.map (Int.castRingHom ℝ)
  obtain ⟨i,hi⟩ := one
  obtain ⟨x,hx,hn,ha,hli⟩ := vertex M θ ⟨i,fun j => by simp [M,hi]⟩ pos a
  obtain ⟨c,hc,hs,hdet⟩ := basis rank hli
  obtain ⟨j,hj⟩ := hs (mem_supp.mpr ha)
  obtain ⟨b,hb⟩ := rhs
  have he : (M.submatrix id c) *ᵥ (x ∘ c) = fun i => (b i : ℝ) := by
    rw [← hb, ← hx]
    ext k
    refine Fintype.sum_of_injective c hc (fun i => M k (c i) * x (c i)) (fun i => M k i * x i) ?_ (fun _ => rfl)
    intro u hu
    have hz : x u = 0 := le_antisymm (le_of_not_gt (fun h => hu (hs (mem_supp.mpr h)))) (hn u)
    simp [hz]
  rw [Matrix.submatrix_map] at hdet
  have h := integral_step (B := A.submatrix id c) (x := x ∘ c) (b := b) hdet he j
    (by simpa [Function.comp,hj] using ha)
  rw [Function.comp_apply,hj] at h
  refine ⟨x,hx,hn,h.trans (mul_le_mul_of_nonneg_right ?_ ha.le)⟩
  exact_mod_cast minors c

/-- The lower bound and preservation on the entire real row span hold at once. -/
theorem uniform [Nonempty ι] (A : Matrix ρ ι ℤ) (θ : ι → ℝ) (E : ℕ)
    (one : ∃ i, ∀ j, A i j = 1)
    (rank : Submodule.span ℝ (Set.range (A.map (Int.castRingHom ℝ)).col) = ⊤)
    (minors : ∀ c : ρ → ι, (A.submatrix id c).det.natAbs ≤ E)
    (pos : ∀ j, 0 < θ j) (mass : ∑ j, θ j = 1)
    (rhs : ∃ b : ρ → ℤ, (A.map (Int.castRingHom ℝ)).mulVec θ = fun i => (b i : ℝ)) :
    ∃ w : ι → ℝ, (∑ j, w j = 1) ∧ (∀ j, 1 ≤ (Fintype.card ι : ℝ) * E * w j) ∧
      ∀ r ∈ Submodule.span ℝ (Set.range (A.map (Int.castRingHom ℝ)).row),
        r ⬝ᵥ w = r ⬝ᵥ θ := by
  classical
  choose x hx hn hlarge using large A θ E one rank minors pos rhs
  let M := A.map (Int.castRingHom ℝ)
  let n := (Fintype.card ι : ℝ)
  have hn0 : n ≠ 0 := by unfold n; exact_mod_cast (Fintype.card_ne_zero (α := ι))
  let w := n⁻¹ • ∑ i, x i
  have he : M *ᵥ w = M *ᵥ θ := by
    unfold w
    rw [mulVec_smul,mulVec_sum]
    have hx' : ∀ i, M *ᵥ x i = M *ᵥ θ := hx
    simp_rw [hx']
    rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    change (n⁻¹ * n) • _ = _
    rw [inv_mul_cancel₀ hn0,one_smul]
  refine ⟨w,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := one
    simpa [M,mulVec,dotProduct,hi,mass] using congrFun he i
  · intro j
    have hu : 1 ≤ (E : ℝ) * (∑ i, x i j) :=
      (hlarge j).trans (mul_le_mul_of_nonneg_left
        (single_le_sum (fun i _ => hn i j) (mem_univ j)) (Nat.cast_nonneg _))
    change 1 ≤ n * E * (n⁻¹ * (∑ i, x i) j)
    rw [Finset.sum_apply,mul_assoc,mul_left_comm (E : ℝ),← mul_assoc,mul_inv_cancel₀ hn0,one_mul]
    exact hu
  · intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨i,rfl⟩ := hr
      exact congrFun he i
    | zero => rw [zero_dotProduct,zero_dotProduct]
    | add _ _ _ _ hu hv => rw [add_dotProduct,add_dotProduct,hu,hv]
    | smul c _ _ hu => rw [smul_dotProduct,smul_dotProduct,hu]

assert_kernel_only uniform
#print axioms Zakharov.ShortWeights.uniform
end Zakharov.ShortWeights
