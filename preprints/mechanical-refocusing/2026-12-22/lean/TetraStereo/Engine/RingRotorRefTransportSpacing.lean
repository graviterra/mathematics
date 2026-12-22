import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportSharp

/-!
# Exact moment gap and transport lower bounds on an equally spaced grid

Evaluating the divided difference on alternating signs gives the
normalizing constant without summing binomial coefficients. The same
signs give a feasible dual bound for every transport power.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

variable {A R s : ℝ} {x : ℕ → ℝ} {n : ℕ}

private theorem alternating (hx : ∀ j, x j = A + (j:ℝ)*s) (hs : 0 < s)
    (f : ℕ → ℝ) (hf : ∀ j, f (j+1) = -f j) (i n : ℕ) :
    dd x i n f * ((n.factorial:ℝ)*s^n) = f i * (-2)^n := by
  induction n generalizing i with
  | zero => simp [dd]
  | succ n ih =>
    have e : x (i+(n+1)) - x i = ((n:ℝ)+1)*s := by
      rw [hx,hx]
      push_cast
      ring
    have r : (((n+1).factorial:ℝ)*s^(n+1)) =
        (((n:ℝ)+1)*s) * ((n.factorial:ℝ)*s^n) := by
      rw [Nat.factorial_succ,pow_succ]
      push_cast
      ring
    rw [dd,e,r,← mul_assoc,div_mul_cancel₀ _ (by positivity),sub_mul,ih,ih,hf,pow_succ]
    ring

private theorem parity_value
    (f : ℝ → ℝ) (hf : ∀ j, f (x j) = (-1:ℝ)^n * (-1)^j)
    {b : ℕ} {a : ℝ} (ha : a ∈ (parity n b).image x) :
    f a = (-1:ℝ)^b := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
  rw [Finset.mem_range] at hi
  rw [hf,← pow_add,show n + i = 2*((n-i)/2+i) + b by omega,pow_add,pow_mul]
  simp

private theorem constant_value (μ : Atoms R) (hm : μ.mass = 1)
    (f : ℝ → ℝ) {c : ℝ} (hc : ∀ z ∈ μ.s, f z = c) : μ.val f = c := by
  calc
    _ = ∑ z ∈ μ.s, μ.f z * (1*c) := Finset.sum_congr rfl fun z hz => by rw [one_mul,hc _ hz]
    _ = μ.mass * c := by simp only [Atoms.mass,Atoms.val,Finset.sum_mul,mul_assoc]
    _ = c := by rw [hm,one_mul]

/-- The extremizing families for the two support conventions. With
d+1 = 2r-1 both supports have at most r atoms. With d+1 = 2r only
the first is capped at r. Every cross-support distance is at least s. -/
theorem spacing (A R s : ℝ) (d : ℕ) (ha : 0 ≤ A) (hs : 0 < s)
    (hr : A + ((d:ℝ)+1)*s ≤ R) :
    ∃ μ ν : Atoms R, μ.mass = 1 ∧ ν.mass = 1 ∧
      μ.s.card ≤ (d+2)/2 ∧ ν.s.card ≤ (d+3)/2 ∧
      (∀ a ∈ μ.s ∪ ν.s, ∃ i ≤ d+1, a = A + (i:ℝ)*s) ∧
      (∀ a ∈ μ.s, ∀ b ∈ ν.s, s ≤ |b-a|) ∧
      (∀ j < d+1, gap μ ν j = 0) ∧
      gap μ ν (d+1) = ((d+1).factorial:ℝ)*s^(d+1) / 2^d ∧
      s ≤ Wpow μ ν 1 ∧ ∀ k, s^k ≤ Wpow μ ν k := by
  let x (i : ℕ) := A + (i:ℝ)*s
  have hx : StrictMono x := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i:ℝ) < j) hs) _
  have box (i : ℕ) (hi : i ≤ d+1) : 0 ≤ x i ∧ x i ≤ R := by
    have e : (i:ℝ) ≤ d+1 := by exact_mod_cast hi
    exact ⟨by unfold x; positivity, (add_le_add_right (mul_le_mul_of_nonneg_right e hs.le) _).trans hr⟩
  let u := part hx box 1
  let v := part hx box 0
  have he : v.mass = u.mass := by
    apply sub_eq_zero.mp
    rw [Atoms.mass,Atoms.mass,part_difference]
    exact dd_const _ _ _ _ 1 (fun _ _ _ => rfl)
  have hv : 0 < v.mass := by
    apply v.pos_mass
    exact ⟨x (d+1),Finset.mem_image.mpr ⟨d+1,by simp [parity],rfl⟩⟩
  have hu : 0 < u.mass := he ▸ hv
  let μ := u.unit hu
  let ν := v.unit hv
  have hm : μ.mass = 1 := u.unit_mass hu
  have hn : ν.mass = 1 := v.unit_mass hv
  have e (g : ℝ → ℝ) : ν.val g - μ.val g = dd x 0 (d+1) (fun i => g (x i)) / u.mass := by
    rw [Atoms.unit_val,Atoms.unit_val,he,← sub_div,part_difference]
  let f := fun a => (-1:ℝ)^(d+1) * (-1)^(Function.invFun x a)
  have hf (i : ℕ) : f (x i) = (-1:ℝ)^(d+1)*(-1)^i := by
    simp only [f,Function.leftInverse_invFun hx.injective i]
  have fm (a : ℝ) (ha : a ∈ μ.s) : f a = -1 := by
    simpa only [pow_one] using parity_value f hf (b := 1) ha
  have fn (a : ℝ) (ha : a ∈ ν.s) : f a = 1 := by
    simpa only [pow_zero] using parity_value f hf (b := 0) ha
  have sign : ν.val f - μ.val f = 2 := by
    rw [constant_value ν hn f fn,constant_value μ hm f fm]; norm_num
  have sep (a : ℝ) (h₁ : a ∈ μ.s) (b : ℝ) (h₂ : b ∈ ν.s) : s ≤ |b-a| := by
    have ne : a ≠ b := by intro r; linarith [fm _ h₁,fn _ h₂,congrArg f r]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h₂
    have ge (i j : ℕ) (h : i < j) : s ≤ |x j - x i| := by
      have a := hx.monotone (show i+1 ≤ j from h)
      have b : x (i+1) - x i = s := by unfold x; push_cast; ring
      exact (b.symm.le.trans (sub_le_sub a (le_refl (x i)))).trans (le_abs_self _)
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg x e)) with h|h
    · exact ge i j h
    · rw [abs_sub_comm]; exact ge j i h
  have transport_lb (k : ℕ) : s^k ≤ Wpow μ ν k := by
    have t := dual μ ν (hm.trans hn.symm) (by rw [hm]; norm_num) k f (s^k/2)
      (by positivity) (fun a p b q => by
        rw [fm a p, fn b q]
        norm_num
        exact pow_le_pow_left₀ hs.le (sep a p b q) _)
    rw [sign,abs_of_pos (by norm_num : (0:ℝ) < 2),div_mul_cancel₀ _ (by norm_num)] at t
    exact t
  refine ⟨μ,ν,hm,hn,?_,?_,?_,sep,?_,?_,by simpa using transport_lb 1,transport_lb⟩
  · exact Finset.card_image_le.trans ((parity_card (d+1) 1).trans (by omega))
  · exact Finset.card_image_le.trans ((parity_card (d+1) 0).trans (by omega))
  · intro a ha
    rcases Finset.mem_union.mp ha with hi | hi
    all_goals
      obtain ⟨i,hi2,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi2).1),rfl⟩
  · intro i hi; rw [gap,e,dd_monomial hx _ _ _ hi.le,if_neg hi.ne,zero_div]
  · have a := alternating (A := A) (x := x) (fun _ => rfl) hs (fun i => f (x i))
      (fun j => by simp only [hf,pow_succ]; ring) 0 (d+1)
    rw [hf,pow_zero,mul_one,← mul_pow,show (-1:ℝ)*(-2)=2 by norm_num,pow_succ (2:ℝ) d] at a
    rw [e,div_eq_iff hu.ne'] at sign
    rw [sign] at a
    rw [gap,e,dd_monomial hx _ _ _ le_rfl,if_pos rfl]
    apply (div_eq_div_iff hu.ne' (by positivity)).mpr
    linarith only [a]

assert_kernel_only spacing

open Filter
open scoped Topology

/-- No larger Hölder exponent controls even W₁ by the first d+1
moment errors. The examples work on any nondegenerate interval, with
arbitrarily small positive top error and all earlier errors zero. -/
theorem no_better (A R C θ δ : ℝ) (d : ℕ) (ha : 0 ≤ A) (hr : A < R)
    (hδ : 0 < δ) (hθ : 1/((d:ℝ)+1) < θ) :
    ∃ μ ν : Atoms R, μ.mass = 1 ∧ ν.mass = 1 ∧
      μ.s.card ≤ (d+2)/2 ∧ ν.s.card ≤ (d+3)/2 ∧
      (∀ z ∈ μ.s ∪ ν.s, A ≤ z) ∧ (∀ j < d+1, gap μ ν j = 0) ∧
      0 < gap μ ν (d+1) ∧ gap μ ν (d+1) < δ ∧
      C * gap μ ν (d+1) ^ θ < Wpow μ ν 1 := by
  let K := ((d+1).factorial:ℝ)/2^d
  let q := ((d:ℝ)+1)*θ - 1
  have hk : 0 < K := by unfold K; positivity
  have hq : 0 < q := by
    unfold q
    rw [div_lt_iff₀ (by positivity)] at hθ
    linarith
  have a : ∀ᶠ s : ℝ in 𝓝[>] 0, A + ((d:ℝ)+1)*s < R := by
    have c : Continuous (fun s : ℝ => A + ((d:ℝ)+1)*s) := by fun_prop
    exact ((c.tendsto 0).eventually (gt_mem_nhds (by simpa using hr))).filter_mono
      nhdsWithin_le_nhds
  have b : ∀ᶠ s : ℝ in 𝓝[>] 0, K*s^(d+1) < δ := by
    have c : Continuous (fun s : ℝ => K*s^(d+1)) := by fun_prop
    exact ((c.tendsto 0).eventually (gt_mem_nhds (by simpa using hδ))).filter_mono
      nhdsWithin_le_nhds
  have c : ∀ᶠ s : ℝ in 𝓝[>] 0, C*K^θ*s^q < 1 := by
    have ht : ContinuousAt (fun s : ℝ => C*K^θ*s^q) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hq.le))
    exact (ht.eventually (gt_mem_nhds (by simp [Real.zero_rpow hq.ne']))).filter_mono
      nhdsWithin_le_nhds
  have p : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := (p.and (a.and (b.and c))).exists
  have pos : 0 < s := hs
  obtain ⟨μ,ν,hm,hn,cm,cn,hbox,_,lo,top,lb,_⟩ := spacing A R s d ha pos h₁.le
  refine ⟨μ,ν,hm,hn,cm,cn,?_,lo,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := hbox z hz
    exact le_add_of_nonneg_right (by positivity)
  have he : gap μ ν (d+1) = K*s^(d+1) := by rw [top]; unfold K; ring
  rw [he]
  refine ⟨by positivity,h₂,lt_of_lt_of_le ?_ lb⟩
  have e : (s^(d+1))^θ = s^q*s := by
    rw [← Real.rpow_natCast,← Real.rpow_mul pos.le,← Real.rpow_add_one pos.ne']
    push_cast
    simp [q]
  rw [Real.mul_rpow hk.le (pow_nonneg pos.le _),e,← mul_assoc,← mul_assoc]
  exact (mul_lt_mul_of_pos_right h₃ pos).trans_eq (one_mul _)

assert_kernel_only no_better
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
