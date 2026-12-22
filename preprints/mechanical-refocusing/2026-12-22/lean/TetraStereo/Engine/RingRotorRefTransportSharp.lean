import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportParts

/-! # Sharpness on every nondegenerate positive interval, without confluent limits -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

variable {R : ℝ} {μ ν : Atoms R}

theorem dual (μ ν : Atoms R) (hm : μ.mass = ν.mass) (hp : 0 < μ.mass)
    (n : ℕ) (g : ℝ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ a ∈ μ.s, ∀ b ∈ ν.s, D * |g b - g a| ≤ |b-a|^n) :
    D * |ν.val g - μ.val g| ≤ Wpow μ ν n := by
  obtain ⟨l,_,hl,_⟩ := adaptive μ ν hm hp
  apply le_csInf (show {q : ℝ | ∃ l, Match μ ν l ∧ cost l n = q}.Nonempty from ⟨_,l,hl,rfl⟩)
  rintro q ⟨s,hs,rfl⟩
  rw [← hs.dst,← hs.src]
  have leg := hs.legal
  clear hs
  induction s with
  | nil => simp [tally,cost]
  | cons p s ih =>
    obtain ⟨hw,ha,hb⟩ := leg p (by simp)
    have e := ih (fun q hq => leg q (by simp [hq]))
    simp only [cost,tally_cons] at e ⊢
    rw [add_sub_add_comm,← mul_sub]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hD).trans
    rw [mul_add,abs_mul,abs_of_pos hw,mul_left_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ ha _ hb) hw.le) e

theorem clusters (A R q : ℝ) (hA : A < R) (hq : 0 < q) (h1 : q < 1)
    (d k : ℕ) :
    ∃ x : ℕ → ℝ, StrictMono x ∧ (∀ i ≤ d+1, A ≤ x i ∧ x i ≤ R) ∧
      (R-A)*q ≤ x (k+1) - x k := by
  let W := R-A
  have hw : 0 < W := sub_pos.mpr hA
  let v := W*(1-q)/(d+1:ℝ)
  have hv : 0 < v := div_pos (mul_pos hw (sub_pos.mpr h1)) (by positivity)
  let x (i : ℕ) := A + v*i + if i ≤ k then 0 else W*q
  refine ⟨x,?_,?_,?_⟩
  · intro i j hij
    have lt : (i:ℝ) < j := by exact_mod_cast hij
    unfold x
    apply add_lt_add_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_left lt hv) _)
    split_ifs <;> first | exact le_rfl | exact (mul_pos hw hq).le | omega
  · intro i hi
    have hi' : (i:ℝ) ≤ d+1 := by exact_mod_cast hi
    have hl := mul_le_mul_of_nonneg_left hi' hv.le
    have e : v*(d+1:ℝ) = W*(1-q) := div_mul_cancel₀ _ (by positivity)
    have hu : 0 ≤ W*q := (mul_pos hw hq).le
    have eW : W = R-A := rfl
    unfold x
    split <;> constructor <;> nlinarith [mul_nonneg hv.le (Nat.cast_nonneg (α := ℝ) i)]
  · simp only [x,if_neg (show ¬k+1 ≤ k by omega),if_pos (le_refl _),Nat.cast_add,Nat.cast_one]
    change W*q ≤ _
    linarith

theorem gap_dual {x : ℕ → ℝ} (hx : StrictMono x) {W : ℝ} (hw : 0 < W)
    (n k : ℕ) (h : W ≤ x (k+1) - x k) (hm : μ.mass = ν.mass) (hp : 0 < μ.mass)
    (hs : ∀ a ∈ μ.s ∪ ν.s, ∃ i ≤ n, a = x i)
    (he : ∀ g, ν.val g - μ.val g = dd x 0 n (fun i => g (x i)) * gap μ ν n) :
    W^n * (|dd x 0 n (jump k)| * |gap μ ν n|) ≤ Wpow μ ν n := by
  let g (a : ℝ) := if a ≤ x k then (0:ℝ) else 1
  have e : (fun i => g (x i)) = jump k := by funext i; simp [g,hx.le_iff_le,jump]
  rw [← abs_mul,← e,← he g]
  apply dual _ _ hm hp _ _ _ (pow_nonneg hw.le _)
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := hs a (Finset.mem_union_left _ ha)
  obtain ⟨j,_,rfl⟩ := hs b (Finset.mem_union_right _ hb)
  have lower (i j : ℕ) (hi : i ≤ k) (hj : ¬j ≤ k) : W^n ≤ |x j-x i|^n := by
    apply pow_le_pow_left₀ hw.le
    exact (h.trans (sub_le_sub (hx.monotone (by omega : k+1 ≤ j)) (hx.monotone hi))).trans
      (le_abs_self _)
  simp only [g,hx.le_iff_le]
  split_ifs with hj hi hi
  · simp
  · rw [abs_sub_comm (x j)]
    simpa using lower j i hj hi
  · simpa using lower i j hi hj
  · simp

open scoped Topology
/-- Both E6 constants are optimal, for every d = n−1, even with a fixed
positive lower bound on all the nodes and exact equality of lower moments. -/
theorem sharp (A R : ℝ) (ha : 0 ≤ A) (hr : A < R) (d : ℕ) (C : ℝ) (hc : C < middle d) :
    ∃ μ ν : Atoms R, μ.mass = 1 ∧ ν.mass = 1 ∧
      μ.s.card ≤ (d+2)/2 ∧ ν.s.card ≤ (d+3)/2 ∧
      (∀ a ∈ μ.s ∪ ν.s, A ≤ a) ∧ (∀ j < d+1, gap μ ν j = 0) ∧
      0 < gap μ ν (d+1) ∧ C * |gap μ ν (d+1)| < Wpow μ ν (d+1) := by
  have co : Continuous (fun q : ℝ => q^(d+1) * middle d) := by fun_prop
  have he : ∀ᶠ q : ℝ in 𝓝 1, 0 < q ∧ C < q^(d+1)*middle d :=
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).and
      (co.continuousAt.eventually (lt_mem_nhds (by simpa using hc)))
  obtain ⟨q,hq',hq,hc'⟩ := he.exists_lt
  obtain ⟨x,hx,hb,hg⟩ := clusters A R q hr hq hq' d (d/2)
  obtain ⟨μ,ν,hu,hv,cu,cv,hs,hp,hl,hv'⟩ :=
    normalized hx (fun i hi => ⟨ha.trans (hb i hi).1,(hb i hi).2⟩)
  have hw := sub_pos.mpr hr
  have E : middle d ≤ (R-A)^(d+1)*|dd x 0 (d+1) (jump (d/2))| :=
    jump_abs hx hw _ _ (by omega) (sub_le_sub (hb _ le_rfl).2 (hb 0 (by omega)).1)
  have b := gap_dual hx (mul_pos hw hq) (d+1) _ hg (hu.trans hv.symm)
    (by rw [hu]; norm_num) hs hv'
  refine ⟨μ,ν,hu,hv,cu,cv,?_,hl,hp,?_⟩
  · intro a h
    obtain ⟨i,hi,rfl⟩ := hs a h
    exact (hb i hi).1
  apply lt_of_lt_of_le _ b
  have e := hc'.trans_le (mul_le_mul_of_nonneg_left E (pow_nonneg hq.le _))
  rw [mul_pow]
  convert mul_lt_mul_of_pos_right e (abs_pos.mpr hp.ne') using 1
  ring

assert_kernel_only dual
assert_kernel_only sharp
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
