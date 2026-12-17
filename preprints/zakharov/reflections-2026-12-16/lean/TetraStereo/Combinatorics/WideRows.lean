import TetraStereo.Combinatorics.WideLayers

/-!
# Separating interior projections

If a nonconstant integral row takes at least three values, there is
a second independent bounded row. Give a middle level a positive
barycentric representation involving every label and separate it
by the finite character obstruction.
-/

namespace Zakharov.Family

open Phase Filter Finset EmptySimplexPacking
open scoped Classical
variable {d n : ℕ}

theorem separate_weights (f : Family d n) [Nontrivial (Fin n)]
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (t : Fin n) :
    ∃ r : Row (Fin n), f.Global r ∧ ∑ i, w i * ((r i : ℝ) - r t) ≠ 0 := by
  let M := ∑ i, w i
  have hm : 0 < M := sum_pos (fun i _ => hw i) univ_nonempty
  let θ (i : Fin n) := w i / M
  have ht (i) : 0 < θ i := div_pos (hw i) hm
  have total : ∑ i, θ i = 1 := by
    unfold θ
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hm.ne'
  obtain ⟨L,hL⟩ := finite_box ht total
  have pick : ∀ᶠ j in (u : Filter ℕ), ∃ a b : Fin n → Fin (L+1),
      NullRow (f.X j) (diff a b) ∧
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (θ i : ℂ) * (diff a b i : ℂ)) ≠ 1 := by
    refine Eventually.of_forall fun j => ?_
    letI : NeZero (f.p j) := ⟨(f.prime j).ne_zero⟩
    exact hL (f.hollow j)
  obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp pick
  obtain ⟨b,hb⟩ := Ultrafilter.eventually_exists_iff.mp ha
  let r := diff a b
  refine ⟨r, (f.affine _ _).mpr ?_,?_⟩
  · refine hb.mono fun j hj => ?_
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    obtain ⟨c,v,he⟩ := (nullRow_iff_affine _ _).mp hj.1
    exact ⟨c,v,fun i _ => he i⟩
  · intro hz
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_eq_zero] at hz
    have hθ : ∑ i, θ i * (r i : ℝ) = r t := by
      simp only [θ,div_mul_eq_mul_div]
      simp only [div_eq_mul_inv,← sum_mul]
      rw [hz]
      exact mul_div_cancel_left₀ _ hm.ne'
    have cast : (∑ i, (θ i : ℂ) * (r i : ℂ)) = r t := by exact_mod_cast hθ
    obtain ⟨_,_,bad⟩ := hb.exists
    apply bad
    change Complex.exp (2 * Real.pi * Complex.I * ∑ i, (θ i : ℂ) * (r i : ℂ)) = 1
    rw [cast,Complex.exp_eq_one_iff]
    exact ⟨r t,mul_comm _ _⟩

theorem varies (f : Family d n) [Nontrivial (Fin n)] :
    ∃ r : Row (Fin n), f.Global r ∧ ∃ i k, r i ≠ r k := by
  obtain ⟨t⟩ := (inferInstance : Nonempty (Fin n))
  obtain ⟨r,hr,h⟩ := f.separate_weights (fun _ => 1) (fun _ => one_pos) t
  refine ⟨r,hr,?_⟩
  by_contra! he
  exact h (sum_eq_zero fun i _ => by rw [he i t, sub_self, mul_zero])

private theorem balance (v : Fin n → ℝ) (a b : Fin n) (ha : v a < 0) (hb : 0 < v b) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i * v i = 0 := by
  let s := ∑ i, v i
  have make (t : Fin n) (q : ℝ) (hq : 0 ≤ q) (eq : q * v t = -s) :
      ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i * v i = 0 := by
    refine ⟨fun i => 1 + if i=t then q else 0, fun i => ?_, ?_⟩
    · dsimp only
      split <;> linarith
    · simp only [add_mul, one_mul, ite_mul,zero_mul,sum_add_distrib]
      rw [sum_ite_eq' _ t, if_pos (mem_univ _),eq]
      exact add_neg_cancel _
  rcases le_total 0 s with hs|hs
  · exact make a (-s/v a) (div_nonneg_of_nonpos (by linarith) ha.le) (div_mul_cancel₀ _ ha.ne)
  · exact make b (-s/v b) (div_nonneg (by linarith) hb.le) (div_mul_cancel₀ _ hb.ne')

def area (r s : Row (Fin n)) (t a i : Fin n) : ℤ :=
  (s i - s t) * (r a - r t) - (r i - r t) * (s a - s t)

theorem third_level (f : Family d n) [Nontrivial (Fin n)] (r : Row (Fin n))
    (a t b : Fin n) (ha : r a < r t) (hb : r t < r b) :
    ∃ s, f.Global s ∧ ∃ i, area r s t a i ≠ 0 := by
  obtain ⟨w,hw,h⟩ := balance (fun i => (r i:ℝ) - r t) a b
    (sub_neg.mpr (by exact_mod_cast ha)) (sub_pos.mpr (by exact_mod_cast hb))
  obtain ⟨s,hs,hsep⟩ := f.separate_weights w hw t
  refine ⟨s,hs,?_⟩
  by_contra! he
  have q (i : Fin n) : ((s i:ℝ)-s t)*((r a:ℝ)-r t) = ((r i:ℝ)-r t)*((s a:ℝ)-s t) := by
    exact_mod_cast (sub_eq_zero.mp (he i))
  have hn : (r a:ℝ)-r t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne)
  apply hsep
  apply mul_right_cancel₀ hn
  rw [zero_mul,Finset.sum_mul]
  simp_rw [mul_assoc, q, ← mul_assoc]
  rw [← Finset.sum_mul,h,zero_mul]

assert_kernel_only separate_weights
assert_kernel_only varies
assert_kernel_only third_level
end Zakharov.Family
