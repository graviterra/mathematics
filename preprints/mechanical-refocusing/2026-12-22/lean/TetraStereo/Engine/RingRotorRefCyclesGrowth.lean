import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesCrossing

/-! # From a closed budget survey to a global growth inequality -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Cycles

open Set Real Filter Endpoint Refocus
open scoped Topology InnerProductSpace

variable {f : ℝ → ℝ} {q v : ℝ → ℝ} {a b c t k : ℝ}
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {d : X} {Q V : ℝ → X}

variable {h : ℝ} {G : X → X} {M : Set ℝ} {U : ℝ → ℝ}

/-- No well-posedness of the rival is used. The report includes only its
closed triples. The sign test need only hold for the selected coordinate. -/
theorem report (hd : ⟪d,d⟫_ℝ = 1) (proj : ∀ x, ⟪d,G x⟫_ℝ = f ⟪d,x⟫_ℝ)
    (work : Work f U) (hh : 0 < h) (hm : h ∈ M)
    (sign : ∀ x y k, (x,y,k) ∈ observation G M → |⟪d,y⟫_ℝ| = |⟪d,x⟫_ℝ|)
    (hb : 0 ≤ b) {x y : X} (hx : b < ⟪d,x⟫_ℝ) (hy : ⟪d,y⟫_ℝ < 0)
    (e : (x,y,k) ∈ observation G M) : growth U h b ⟪d,x⟫_ℝ (k+U ⟪d,x⟫_ℝ) := by
  let S : Set (Ticket X) := {p | ⟪d,p.1⟫_ℝ ≤ b ∨ 0 ≤ ⟪d,p.2.1⟫_ℝ ∨
    growth U h b ⟪d,p.1⟫_ℝ (p.2.2 + U ⟪d,p.1⟫_ℝ)}
  have cv := work.diff.continuous
  have cs : IsClosed S := by
    unfold S growth
    have ca : Continuous (fun p : Ticket X => ⟪d,p.1⟫_ℝ) := by fun_prop
    have cb : Continuous (fun p : Ticket X => ⟪d,p.2.1⟫_ℝ) := by fun_prop
    have ce : Continuous (fun p : Ticket X => p.2.2 + U ⟪d,p.1⟫_ℝ) := by fun_prop
    refine (isClosed_le ca (continuous_const (y := b))).union
      ((isClosed_le (continuous_const (y := (0:ℝ))) cb).union
        ((isClosed_le (continuous_const (y := U b)) ce).inter ?_))
    by_cases mo : MonotoneOn U (Ici 0)
    · simp only [mo,true_implies]
      exact isClosed_le (by fun_prop) (by fun_prop)
    · simp [mo]
      exact isClosed_univ
  suffices observation G M ⊆ S from ((this e).resolve_left hx.not_ge).resolve_left hy.not_ge
  apply closure_minimal _ cs
  rintro ⟨x,y,k⟩ ⟨p,⟨q,v,t,m,_,ex,ey,ep⟩,lt⟩
  change q 0 = x at ex
  change q t = y at ey
  change p < k at lt
  subst x y p
  apply or_iff_not_imp_left.mpr
  intro hi
  apply or_iff_not_imp_left.mpr
  intro hj
  have a : Motion f (fun t => ⟪d,q t⟫_ℝ) (fun t => ⟪d,v t⟫_ℝ) := by
    constructor
    · exact fun t => (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (m.position t)
    · intro t
      rw [← proj]
      exact (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (m.velocity t)
  refine crossing a work ?_ hh hb (lt_of_not_ge hi) (t := t) (lt_of_not_ge hj) ?_
  · intro r
    exact sign _ _ (kinetic (v r) + 1) (subset_closure
      ⟨kinetic (v r),⟨_,_,h,m.shift r,hm,by simp,rfl,by simp⟩,by simp⟩)
  · apply le_trans _ lt.le
    have hn : ‖d‖ = 1 := by nlinarith [norm_nonneg d,show ‖d‖^2 = 1 by simpa using hd]
    have z := norm_inner_le_norm d (v 0) (𝕜 := ℝ)
    rw [hn,one_mul] at z
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) z _) (by norm_num)

/-- Strict monotonicity follows with a uniform quadratic increment bound. -/
theorem coercive (hd : ⟪d,d⟫_ℝ = 1) (proj : ∀ x, ⟪d,G x⟫_ℝ = f ⟪d,x⟫_ℝ)
    (work : Work f U) (hh : 0 < h) (hm : h ∈ M)
    (sign : ∀ x y k, (x,y,k) ∈ observation G M → |⟪d,y⟫_ℝ| = |⟪d,x⟫_ℝ|)
    (flip : ∀ a : ℝ, 0 < a → (a • d,-(a • d),0) ∈ observation G M) :
    StrictMonoOn U (Ici 0) ∧ ∀ a b : ℝ, 0 ≤ b → b < a → (a-b)^2 ≤ 2*h^2*(U a-U b) := by
  have key (a b : ℝ) (hb : 0 ≤ b) (ha : b < a) : growth U h b a (U a) := by
    have pa := hb.trans_lt ha
    have e : ⟪d,a • d⟫_ℝ = a := by rw [real_inner_smul_right,hd,mul_one]
    simpa only [e,zero_add] using report hd proj work hh hm sign hb
      (x := a • d) (y := -(a • d)) (by rwa [e]) (by rw [inner_neg_right,e]; exact neg_lt_zero.mpr pa)
      (flip a pa)
  have mo : MonotoneOn U (Ici 0) := by
    intro b hb a _ hba
    rcases hba.eq_or_lt with rfl|e
    · exact le_rfl
    exact (key a b hb e).1
  have l := fun a b hb ha => (key a b hb ha).2 mo
  refine ⟨fun b hb a _ ha => ?_,l⟩
  exact sub_pos.mp (pos_of_mul_pos_right ((sq_pos_of_pos (sub_pos.mpr ha)).trans_le
    (l a b hb ha)) (by positivity))

assert_kernel_only report
assert_kernel_only coercive
end TetraStereo.Engine.RingSaddle.Passage.Cycles
end
