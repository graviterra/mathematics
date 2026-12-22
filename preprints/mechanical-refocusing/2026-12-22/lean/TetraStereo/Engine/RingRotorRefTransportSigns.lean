import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportBeta

/-! # The two directional counts for a monotone match -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

theorem Floor.prepend {a b σ c : ℝ} {t : List ℝ} (h : Floor t σ a b) (hc : c ≤ a) :
    Floor (c::t) σ a b := by
  obtain ⟨j,k,hjk,h⟩ := h
  refine ⟨j+1,k,by simp only [List.length_cons]; omega,fun x hx => ?_⟩
  rw [pow_succ,poly,show (x-a)^j * (x-a) * (b-x)^k =
      (x-a) * ((x-a)^j * (b-x)^k) by ring, mul_left_comm σ]
  exact mul_le_mul (sub_le_sub_left hc x) (h x hx)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.1) _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
    (sub_nonneg.mpr (hc.trans hx.1))

theorem left_floor (a b : ℝ) (t : List ℝ) (ht : ∀ c ∈ t, b ≤ c) :
    Floor t ((-1)^t.length) a b := by
  refine ⟨0,t.length,zero_add _,fun x hx => ?_⟩
  rw [pow_zero,one_mul]
  induction t with
  | nil => simp [poly]
  | cons c t ih =>
    have hc := ht c (by simp)
    have hi := ih fun d hd => ht d (by simp [hd])
    rw [List.length_cons,pow_succ,pow_succ,poly,show (-1:ℝ)^t.length * -1 *
      ((x-c) * poly t x) = (-1)^t.length * poly t x * (c-x) by ring]
    exact mul_le_mul hi (sub_le_sub_right hc x) (sub_nonneg.mpr hx.2)
      ((pow_nonneg (sub_nonneg.mpr hx.2) _).trans hi)

structure Move where
  a : ℝ
  b : ℝ
  w : ℝ

def Fits (t : List ℝ) (σ : ℝ) (p : Move) :=
  if p.a ≤ p.b then Floor t σ p.a p.b else Floor t (-σ) p.b p.a

def phase (a b : ℝ) (t : List ℝ) : ℝ :=
  if a ≤ b then (-1)^t.length else -((-1)^t.length)

theorem first_fits {a b w : ℝ} {t : List ℝ} (h : ∀ c ∈ t, max a b ≤ c) :
    Fits t (phase a b t) ⟨a,b,w⟩ := by
  by_cases hab : a ≤ b
  · simp only [Fits,phase,if_pos hab]
    exact left_floor _ _ _ fun c hc => (le_max_right _ _).trans (h c hc)
  · simp only [Fits,phase,if_neg hab,neg_neg]
    exact left_floor _ _ _ fun c hc => (le_max_left _ _).trans (h c hc)

theorem Fits.prepend {p : Move} {c σ : ℝ} {t : List ℝ} (h : Fits t σ p)
    (ha : c ≤ p.a) (hb : c ≤ p.b) : Fits (c::t) σ p := by
  unfold Fits at *
  split at h <;> rename_i e
  · rw [if_pos e]; exact h.prepend ha
  · rw [if_neg e]; exact h.prepend hb

/-- The two budgets are simultaneous. A right-to-left change consumes a
source, a left-to-right change consumes a destination. -/
structure Pattern (a b R : ℝ) (s u : ℕ) (l : List Move) (t : List ℝ) : Prop where
  ordered : ∀ p ∈ l, a ≤ p.a ∧ b ≤ p.b
  box : ∀ c ∈ t, max a b ≤ c ∧ c ≤ R
  fits : ∀ p ∈ l, Fits t (phase a b t) p
  src : t.length + 1 + (if a ≤ b then 1 else 0) ≤ 2*s
  dst : t.length + 1 + (if a ≤ b then 0 else 1) ≤ 2*u

theorem Pattern.step {a b x y R w : ℝ} {s u m n : ℕ} {l : List Move} {t : List ℝ}
    (h : Pattern x y R m n l t)
    (ha : a ≤ x) (hb : b ≤ y) (har : a ≤ R) (hbr : b ≤ R)
    (hs : m ≤ s) (hu : n ≤ u) (hd : a < x → m < s) (he : b < y → n < u) :
    ∃ v, Pattern a b R s u (⟨a,b,w⟩::l) v := by
  have ho : ∀ p ∈ (⟨a,b,w⟩::l : List Move), a ≤ p.a ∧ b ≤ p.b := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨le_rfl,le_rfl⟩
    exact ⟨ha.trans (h.ordered _ hp).1,hb.trans (h.ordered _ hp).2⟩
  have hx : ∀ c ∈ t, max a b ≤ c ∧ c ≤ R := fun c hc =>
    ⟨(max_le_max ha hb).trans (h.box _ hc).1,(h.box _ hc).2⟩
  have H := h.src
  have K := h.dst
  by_cases e : a ≤ b ↔ x ≤ y
  · have ep : phase a b t = phase x y t := by simp [phase,e]
    refine ⟨t,ho,hx,?_,by rw [if_congr e rfl rfl]; omega,by rw [if_congr e rfl rfl]; omega⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact first_fits fun c hc => (hx _ hc).1
    rw [ep]
    exact h.fits _ hp
  · have sep : max a b ≤ min x y := by
      rcases le_total a b with h1 | h1
      · have h2 : ¬ x ≤ y := fun h2 => e (iff_of_true h1 h2)
        rw [max_eq_right h1,min_eq_right (le_of_not_ge h2)]; exact hb
      · by_cases h2 : x ≤ y
        · rw [max_eq_left h1,min_eq_left h2]; exact ha
        have h3 : a ≤ b := by by_contra h3; exact e (iff_of_false h3 h2)
        rw [max_eq_right h3,min_eq_right (le_of_not_ge h2)]; exact hb
    have ep : phase a b (max a b :: t) = phase x y t := by
      unfold phase
      split_ifs with h₁ h₂ <;> simp_all only [List.length_cons,pow_succ,mul_neg_one,neg_neg,
        iff_self,not_true_eq_false]
    have hx' : ∀ c ∈ max a b :: t, max a b ≤ c ∧ c ≤ R := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨le_rfl,max_le har hbr⟩
      exact hx _ hc
    have hm : a ≤ b → ¬ x ≤ y → m < s := fun i j => hd (lt_of_le_of_lt (i.trans hb) (lt_of_not_ge j))
    have hn : ¬ a ≤ b → x ≤ y → n < u := fun i j => he (lt_of_lt_of_le (lt_of_not_ge i) (ha.trans j))
    refine ⟨_,ho,hx',?_,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact first_fits fun c hc => (hx' _ hc).1
      rw [ep]
      exact (h.fits _ hp).prepend (sep.trans ((min_le_left _ _).trans (h.ordered _ hp).1))
        (sep.trans ((min_le_right _ _).trans (h.ordered _ hp).2))
    all_goals
      rw [List.length_cons]
      by_cases i : a ≤ b <;> by_cases j : x ≤ y <;> simp [i,j] at e H K hm hn ⊢ <;> omega

assert_kernel_only Pattern.step
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
