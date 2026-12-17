import TetraStereo.Combinatorics.ShortMinors
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# The binary branching bound for saturated integer tests

Use one distinguishing test per pair of witnesses. Their integral averages,
measured relative to one fixed witness, factor through the nonconstant rows.
Independence modulo two lifts to the reals, so these difference vectors have
at most as many binary degrees of freedom as there are nonconstant rows.
-/

namespace Zakharov.ShortParity
open Finset Matrix

variable {ι J K : Type*} {t : ℕ}

/-- Membership in the saturation of the integer row lattice. -/
def sat (M : Matrix (Fin (t+1)) ι ℤ) (r : ι → ℤ) : Prop :=
  (fun i => (r i : ℚ)) ∈ Submodule.span ℚ (Set.range (M.map (Int.castRingHom ℚ)).row)

private theorem independent_real [Fintype J] [Fintype K] (A : Matrix J K ℤ)
    (h : LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row) :
    LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row := by
  classical
  obtain ⟨c,_,hc⟩ := ShortMinors.exists_minor _ h
  apply ShortMinors.independent_of_minor _ c
  have hcast (F : Type) [Field F] : ((A.submatrix id c).det : F) =
      ((A.map (Int.castRingHom F)).submatrix id c).det :=
    (Int.castRingHom F).map_det _
  rw [← hcast] at hc ⊢
  exact fun he => hc (by rw [Int.cast_eq_zero.mp he, Int.cast_zero])

private theorem count [Fintype J] [Fintype K] (D : J → K → ℤ) (u : Fin t → K → ℝ)
    (hi : Function.Injective (fun j k => (D j k : ZMod 2)))
    (hs : ∀ j, (fun k => (D j k : ℝ)) ∈ Submodule.span ℝ (Set.range u)) :
    Fintype.card J ≤ 2^t := by
  classical
  let F := fun j k => (D j k : ZMod 2)
  let V := Submodule.span (ZMod 2) (Set.range F)
  obtain ⟨I,a,ha,hsp,hli⟩ := exists_linearIndependent' (ZMod 2) F
  letI : Fintype I := Fintype.ofInjective a ha
  have hdim : Module.finrank (ZMod 2) V ≤ t := by
    dsimp only [V]
    rw [← hsp,finrank_span_eq_card hli]
    let A : Matrix I K ℤ := Matrix.of (D ∘ a)
    have hr := independent_real A hli
    rw [← finrank_span_eq_card hr]
    refine (Submodule.finrank_mono ?_).trans ((finrank_range_le_card u).trans (Fintype.card_fin _).le)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hs (a i)
  let f : J → V := fun j => ⟨F j,Submodule.subset_span (Set.mem_range_self j)⟩
  apply (Fintype.card_le_of_injective f (fun _ _ h => hi (congrArg Subtype.val h))).trans
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  exact Nat.pow_le_pow_right (by decide) hdim

private theorem coefficients (M : Matrix (Fin (t+1)) ι ℤ)
    (r : ι → ℤ) (hr : sat M r) :
    ∃ c : Fin (t+1) → ℝ, ∀ i, (r i : ℝ) = ∑ b, c b * (M b i : ℝ) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hr
  refine ⟨fun b => (c b : ℝ),fun i => ?_⟩
  have h : (r i : ℚ) = ∑ b, c b * (M b i : ℚ) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, Matrix.map_apply,
      Int.coe_castRingHom] using congrFun hc.symm i
  have h' := congrArg (fun z : ℚ => (z : ℝ)) h
  simpa using h'

variable [Fintype ι]

private theorem midpoint (f g : ι → ℝ) (r : ι → ℤ) (a b : ℤ)
    (ha : ∑ i, f i * (r i : ℝ) = (a : ℝ)) (hb : ∑ i, g i * (r i : ℝ) = (b : ℝ))
    (he : (a : ZMod 2) = (b : ZMod 2)) :
    ∃ v : ℤ, ∑ i, ((f i + g i)/2) * (r i : ℝ) = (v : ℝ) := by
  obtain ⟨s,hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 2).mp he
  have hs' : (b : ℝ) - a = 2 * s := by exact_mod_cast hs
  refine ⟨a+s,?_⟩
  simp only [div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib, ha, hb, Int.cast_add]
  linarith

private theorem difference (M : Matrix (Fin (t+1)) ι ℤ) (one : ∀ i, M 0 i = 1)
    (r : ι → ℤ) (c : Fin (t+1) → ℝ) (hc : ∀ i, (r i : ℝ) = ∑ b, c b * (M b i : ℝ))
    (f g : ι → ℝ) (hf : ∑ i, f i = 1) (hg : ∑ i, g i = 1) :
    (∑ i, f i * (r i : ℝ)) - (∑ i, g i * (r i : ℝ)) =
      ∑ b : Fin t, (∑ i, (f i - g i) * (M b.succ i : ℝ)) * c b.succ := by
  have ha : (∑ i, f i * (r i : ℝ)) - (∑ i, g i * (r i : ℝ)) =
      ∑ b, (∑ i, (f i - g i) * (M b i : ℝ)) * c b := by
    rw [← sum_sub_distrib]
    simp only [← sub_mul]
    simp only [hc, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,mul_comm (c b)]
  rw [ha, Fin.sum_univ_succ]
  simp only [one,Int.cast_one,mul_one,sum_sub_distrib,hf,hg,sub_self,zero_mul,zero_add]

/-- A family of integral average witnesses separated by nonintegral
midpoints has at most one binary choice per nonconstant row. The row
matrix need not have full rank, and the witnesses may have zero entries. -/
theorem bound [Fintype J] (M : Matrix (Fin (t+1)) ι ℤ) (one : ∀ i, M 0 i = 1)
    (w : J → ι → ℝ) (mass : ∀ j, ∑ i, w j i = 1)
    (integral : ∀ j (r : ι → ℤ), sat M r → ∃ v : ℤ, ∑ i, w j i * (r i : ℝ) = (v : ℝ))
    (sep : ∀ j k, j ≠ k → ∃ r : ι → ℤ, sat M r ∧
      ¬ ∃ v : ℤ, ∑ i, ((w j i + w k i)/2) * (r i : ℝ) = (v : ℝ)) :
    Fintype.card J ≤ 2^t := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h => simp
  | inr h =>
    obtain ⟨a⟩ := h
    let K := {q : J × J // q.1 ≠ q.2}
    choose r hr hsep using fun q : K => sep q.val.1 q.val.2 q.property
    choose c hc using fun q : K => coefficients M (r q) (hr q)
    choose z hz using fun (j : J) (q : K) => integral j (r q) (hr q)
    let D := fun j q => z j q - z a q
    let u := fun (b : Fin t) (q : K) => c q b.succ
    refine count D u ?_ ?_
    · intro j k he
      by_contra hne
      let q : K := ⟨(j,k),hne⟩
      apply hsep q
      apply midpoint (w j) (w k) (r q) (z j q) (z k q) (hz j q) (hz k q)
      have heq : ((z j q - z a q : ℤ) : ZMod 2) = ((z k q - z a q : ℤ) : ZMod 2) :=
        congrFun he q
      simpa using heq
    · intro j
      apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
      refine ⟨fun b => ∑ i, (w j i - w a i) * (M b.succ i : ℝ),?_⟩
      ext q
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,D,Int.cast_sub,← hz,u]
      exact (difference M one (r q) (c q) (hc q) (w j) (w a) (mass j) (mass a)).symm

assert_kernel_only bound
#print axioms Zakharov.ShortParity.bound

end Zakharov.ShortParity
