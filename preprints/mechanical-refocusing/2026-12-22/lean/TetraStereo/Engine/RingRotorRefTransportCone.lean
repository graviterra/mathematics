import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportParts

/-! # The one-sided last moment with simultaneous lower-order errors -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

variable {R δ : ℝ}

def residual (a : Atoms R) (t : List ℝ) (j : ℕ) := a.val (fun x => poly t x * x^j)

theorem residual_split (a : Atoms R) (c : ℝ) (t : List ℝ) (j : ℕ) :
    residual a (c::t) j = residual a t (j+1) - c * residual a t j := by
  unfold residual Atoms.val
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by simp only [poly]; ring

theorem remainder (a b : Atoms R) (hR : 0 ≤ R)
    (t : List ℝ) (ht : ∀ c ∈ t, |c| ≤ R) (i : ℕ)
    (he : ∀ j < i+t.length, |gap a b j| ≤ δ) :
    |residual b t i - residual a t i - gap a b (i+t.length)| ≤
      ((1+R)^t.length-1) * δ := by
  induction t generalizing i with
  | nil => simp [residual,poly,gap]
  | cons c t ih =>
    have ht' : ∀ x ∈ t, |x| ≤ R := fun x h => ht _ (by simp [h])
    rw [List.length_cons] at he ⊢
    have b₁ := ih ht' (i+1) (fun j hj => he j (by omega))
    have b₂ := ih ht' i (fun j hj => he j (by omega))
    have b₃ : |residual b t i - residual a t i| ≤ (1+R)^t.length * δ := by
      have h := abs_sub_le (residual b t i - residual a t i) (gap a b (i+t.length)) 0
      rw [sub_zero,sub_zero] at h
      linarith only [h,b₂,he (i+t.length) (by omega)]
    rw [residual_split,residual_split,show i+(t.length+1) = i+1+t.length by omega,
      show residual b t (i+1) - c * residual b t i - (residual a t (i+1) - c * residual a t i) -
        gap a b (i+1+t.length) = residual b t (i+1) - residual a t (i+1) - gap a b (i+1+t.length)
          - c * (residual b t i - residual a t i) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,pow_succ]
    have c₁ := mul_le_mul (ht c (by simp)) b₃ (abs_nonneg _) hR
    linarith only [b₁,c₁]

theorem poly_append (s t : List ℝ) (x : ℝ) : poly (s++t) x = poly s x * poly t x := by
  induction s with
  | nil => simp [poly]
  | cons c s ih => simp [poly,ih,mul_assoc]

theorem poly_vanish (s : List ℝ) (x : ℝ) (hx : x ∈ s) : poly s x = 0 := by
  induction s with
  | nil => simp at hx
  | cons c s ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp [poly]
    simp [poly,ih h]

theorem cone (a b : Atoms R) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (n : ℕ) (cap : 2*a.s.card ≤ n) (he : ∀ j < n, |gap a b j| ≤ δ) :
    -(((1+R)^n-1) * δ) ≤ gap a b n := by
  let l := a.s.toList
  let t := l ++ l
  have len : t.length ≤ n := by simp [t,l]; omega
  let j := n-t.length
  have eq : j+t.length = n := Nat.sub_add_cancel len
  have ht : ∀ c ∈ t, |c| ≤ R := by
    intro c hc
    simp [t,l] at hc
    rw [abs_of_nonneg (a.box _ hc).1]; exact (a.box _ hc).2
  have ha : residual a t j = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [t,poly_append,poly_vanish l x (by simpa [l] using hx),zero_mul,mul_zero]
  have hb : 0 ≤ residual b t j := by
    refine Finset.sum_nonneg fun x hx => mul_nonneg (b.pos _ hx).le ?_
    change 0 ≤ poly t x * x^j
    rw [show poly t x = poly l x * poly l x by exact poly_append l l x]
    exact mul_nonneg (mul_self_nonneg _) (pow_nonneg (b.box _ hx).1 _)
  have H := remainder a b hR t ht j (by rwa [eq])
  rw [eq,ha,sub_zero] at H
  have hu := mul_le_mul_of_nonneg_right
    (sub_le_sub_right (pow_le_pow_right₀ (show 1 ≤ 1+R by linarith) len) 1) hδ
  linarith only [hu,hb,(abs_le.mp H).2]

/-- A single nonnegative row through a chosen edge replaces full rank
at the last stage. -/
theorem isolate {ι : Type} [Fintype ι] (u w : ι → ℝ) (i : ι) (K A : ℝ)
    (lo : ∀ j, -K ≤ u j) (pos : ∀ j, 0 ≤ w j) (diag : 0 < w i)
    (obs : ∑ j, w j * u j ≤ A) :
    |u i| ≤ max K ((A + (∑ j, w j) * K) / w i - K) := by
  apply abs_le.mpr
  refine ⟨(neg_le_neg (le_max_left _ _)).trans (lo _),le_trans ?_ (le_max_right _ _)⟩
  rw [le_sub_iff_add_le,le_div_iff₀ diag,mul_comm]
  have h := Finset.single_le_sum (f := fun j => w j * (u j + K))
    (fun j _ => mul_nonneg (pos j) (by linarith [lo j])) (Finset.mem_univ i)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at h
  rw [mul_add]
  exact h.trans (add_le_add_left obs _)

assert_kernel_only cone
assert_kernel_only isolate
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
