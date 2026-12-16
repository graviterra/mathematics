import TetraStereo.Combinatorics.SmallPlane
import TetraStereo.Combinatorics.ShortBoundary

/-!
# Compression over a single prime

The two values of an integer affine row can coincide after reduction.
Normalize to zero and one in the rational span before reducing.
-/
namespace Zakharov.Last
open Finset Family EmptySimplexPacking
open scoped Classical

variable {n p k d t m : ℕ} [Fact p.Prime]

/-- One fixed prime suffices for the dimension drop on a fibre. -/
theorem fiber_prime {X : Fin n → Fin (k+d) → ZMod p} (hX : Hollow p X)
    (b : Fin k → Row (Fin n)) (hb : ∀ l, Short.affine X (b l))
    (free : ∀ c : ZMod p, ∀ a : Fin k → ZMod p,
      (∀ i, c + ∑ l, a l * (b l i : ZMod p) = 0) → c = 0 ∧ ∀ l, a l = 0)
    (S : Finset (Fin n)) (z : Fin k → ℤ) (hz : ∀ i ∈ S, ∀ l, b l i = z l) :
    S.card ≤ weak p d := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨Y,hy⟩ := many_fields (d:=k) (e:=d) X (fun l i => (b l i : ZMod p)) hb free
  let g : Fin S.card ≃ ↥S := S.equivFin.symm
  let i (a : Fin S.card) := (g a).val
  apply le_csSup (wBounded Fact.out d)
  refine ⟨fun a l => Y l (i a),?_⟩
  intro a hr s u
  apply g.injective
  apply Subtype.ext
  apply hX (fun q => i (a q)) _ s u
  have hY (l : Fin d) : ∑ q, Y l (i (a q)) = 0 := by
    simpa [sum_apply] using congrFun hr l
  have fixed (q l) : b l (i (a q)) = z l := hz _ (g _).property l
  funext l
  obtain ⟨v,c,w,hw⟩ := hy (fun i => X i l)
    ⟨0,fun t => if t = l then 1 else 0,fun i => by simp⟩
  simp only [sum_apply,Pi.zero_apply,hw,fixed,sum_add_distrib]
  rw [sum_comm]
  simp [← mul_sum,hY,nsmul_eq_mul]

theorem level_prime {X : Fin n → Fin (d+1) → ZMod p} (hX : Hollow p X)
    {r : Row (Fin n)} (hr : Short.affine X r) {i j : Fin n}
    (hne : (r i : ZMod p) ≠ (r j : ZMod p))
    (S : Finset (Fin n)) (c : ℤ) (hc : ∀ i ∈ S, r i = c) :
    S.card ≤ weak p d := by
  revert X
  rw [Nat.add_comm d 1]
  intro X hX hr
  refine fiber_prime (k:=1) (d:=d) hX (fun _ => r) (fun _ => hr) ?_ S (fun _ => c)
    (fun i hi _ => hc i hi)
  intro e a ha
  simp only [Fin.sum_univ_one] at ha
  have hz : a 0 = 0 := (mul_eq_zero.mp (show a 0 * ((r i : ZMod p)-r j) = 0 by
    rw [mul_sub]
    exact sub_eq_zero.mpr (add_left_cancel ((ha i).trans (ha j).symm)))).resolve_right
      (sub_ne_zero.mpr hne)
  exact ⟨by simpa [hz] using ha i,by intro l; fin_cases l; exact hz⟩

def integralRows (A : Matrix (Fin (t+1)) (Fin n) ℤ) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row)

theorem saturated_affine_prime {X : Fin n → Fin d → ZMod p}
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows m A)
    (hp : Short.cost m t < p) (hf : ∀ i, Short.affine X (A.row i))
    {r : Row (Fin n)} (hr : (fun i => (r i : ℚ)) ∈ integralRows A) :
    Short.affine X r := by
  have h := ShortMinors.saturated_mod A (Short.bounds m t) ha.bound ha.independent
    ((Short.product m t).trans_lt hp) r hr
  exact ShortTarget.affine_span (A.map (Int.castRingHom (ZMod p))) X hf _ h

theorem two_levels_prime {X : Fin n → Fin (d+1) → ZMod p} (hX : Hollow p X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows m A)
    (hp : Short.cost m t < p) (hf : ∀ i, Short.affine X (A.row i))
    {r : Row (Fin n)} (hr : (fun i => (r i : ℚ)) ∈ integralRows A)
    {i j : Fin n} (ne : r i ≠ r j) (values : ∀ l, r l = r i ∨ r l = r j) :
    n ≤ 2 * weak p d := by
  let y : Row (Fin n) := fun l => if r l = r i then 0 else 1
  have one : (fun _ : Fin n => (1 : ℚ)) ∈ integralRows A := by
    apply Submodule.subset_span
    exact ⟨0,by funext l; simp [Matrix.row,ha.one]⟩
  have hy : (fun l => (y l : ℚ)) ∈ integralRows A := by
    have hne : (r j : ℚ) - r i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne.symm)
    have e : (fun l => (y l : ℚ)) =
        ((r j : ℚ) - r i)⁻¹ • ((fun l => (r l : ℚ)) - (r i : ℚ) • (fun _ => (1:ℚ))) := by
      funext l
      rcases values l with h|h
      · simp [y,h]
      · simp [y,h,ne.symm,inv_mul_cancel₀ hne]
    rw [e]
    exact (integralRows A).smul_mem _ ((integralRows A).sub_mem hr
      ((integralRows A).smul_mem _ one))
  have hey := saturated_affine_prime ha hp hf hy
  have neq : (y i : ZMod p) ≠ (y j : ZMod p) := by simp [y,ne.symm]
  let S := univ.filter fun l => r l = r i
  have a := level_prime hX hey neq S 0 (fun l hl => if_pos (mem_filter.mp hl).2)
  have b := level_prime hX hey neq Sᶜ 1 (fun l hl => if_neg fun e =>
    mem_compl.mp hl (mem_filter.mpr ⟨mem_univ _,e⟩))
  have htot : S.card + Sᶜ.card = n := by simp
  omega

theorem small_cost_prime_bound {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide) h

omit [Fact p.Prime] in
theorem small_cost_prime (hp : 2^1048576 < p) (ht : t ≤ 6) : Short.cost 126 t < p :=
  (Short.cost_mono (by decide : 0 < 126) ht).trans_lt
    (Short.catalogue_cutoff.trans ((small_cost_prime_bound (by decide : 12074 ≤ 1048576)).trans_lt hp))

assert_kernel_only fiber_prime
assert_kernel_only level_prime
assert_kernel_only saturated_affine_prime
assert_kernel_only two_levels_prime
assert_kernel_only small_cost_prime
end Zakharov.Last
