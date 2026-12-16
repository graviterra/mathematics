import TetraStereo.Combinatorics.LeapGateHolder

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! The whole zero-error fiber is retained, including the case when
the target value is met by several different settings. -/

variable {n k m : ℕ} {D : Layout n k} {F : Vec n → Vec m} {v : Fin m → Wire k}

/-- C selects the trial signals and A the acceptable corrected signals.
For a local bound one may use a neighborhood as C and the whole box as A. -/
def FiberBound (C A : Vec n → Prop) (F : Vec n → Vec m) (z : Vec m) (α : ℝ) :=
  ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ ∀ d, 0 ≤ d → d ≤ δ →
    ∀ x, Box x → C x → ‖F x-z‖ ≤ d →
      ∃ y, Box y ∧ A y ∧ F y = z ∧ ‖x-y‖ ≤ M*d^α

def NoisyFiber (D : Layout n k) (v : Fin m → Wire k) (C A : Vec n → Prop)
    (z : Vec m) (α : ℝ) :=
  ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ ∀ d, 0 ≤ d → d ≤ δ →
    ∀ p, Valid p → Box (D.read p) → C (D.read p) → D.Rows p d →
      ‖report v p-z‖ ≤ d → ∃ q, D.Legal q ∧ A (D.read q) ∧
        report v q = z ∧ ‖p-q‖ ≤ M*d^α

theorem Realizes.fiber_rate (h : Realizes D v F) (C A : Vec n → Prop)
    (z : Vec m) {α : ℝ} (hα : 0 < α) (hu : α ≤ 1) :
    FiberBound C A F z α ↔ NoisyFiber D v C A z α := by
  obtain ⟨B,E,hb,he,hl⟩ := h.layout.bilipschitz
  obtain ⟨K,L,hk,hl',hc⟩ := h.correct
  constructor
  · rintro ⟨M,δ,hm,hδ,hs⟩
    refine ⟨K+B*M*(1+L)^α,min 1 (δ/(1+L)),by positivity,by positivity,
      fun d hd hd' p hp hx hC hr hg => ?_⟩
    obtain ⟨p₁,p₂⟩ := hc _ hx _ hp d hd (hr.test hd)
    have le : (1+L)*d ≤ δ := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 1+L)).mp (le_min_iff.mp hd').2
    have hist : ‖F (D.read p)-z‖ ≤ (1+L)*d := by
      rw [norm_sub_rev] at p₂
      linarith [norm_sub_le_norm_sub_add_norm_sub (F (D.read p)) (report v p) z]
    obtain ⟨y,hy,ha,hz,hy'⟩ := hs _ (by positivity) le _ hx hC hist
    refine ⟨D.encode y,h.layout.legal hy,?_,(h.values y hy).trans hz,?_⟩
    · rwa [h.layout.extract y hy]
    have f : d ≤ d^α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hd (le_min_iff.mp hd').1 hα.le hu
    rw [Real.mul_rpow (by positivity : 0 ≤ 1+L) hd] at hy'
    linarith [norm_sub_le_norm_sub_add_norm_sub p (D.encode (D.read p)) (D.encode y),
      (hl _ _ hx hy).1,mul_le_mul_of_nonneg_left hy' hb,mul_le_mul_of_nonneg_left f hk]
  rintro ⟨M,δ,hm,hδ,ht⟩
  refine ⟨E*M,δ,mul_nonneg he hm,hδ,fun d hd hd' x hx hC hg => ?_⟩
  obtain ⟨q,hq,ha,hz,hq'⟩ := ht d hd hd' _ (h.layout.valid hx)
    (by rwa [h.layout.extract x hx]) (by rwa [h.layout.extract x hx])
    (h.layout.rows hx hd) (by rwa [h.values x hx])
  refine ⟨D.read q,hq.2.2,ha,(h.observes hq).symm.trans hz,?_⟩
  have e := (hl _ _ hx hq.2.2).2
  rw [h.layout.reconstruct hq] at e
  exact e.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq' he)

theorem Realizes.query (h : Realizes D v F) (Q : Vec n → Vec m → Prop) :
    (∃ x, Box x ∧ Q x (F x)) ↔
      ∃ p, D.Legal p ∧ Q (D.read p) (report v p) := by
  constructor
  · rintro ⟨x,hx,hq⟩
    exact ⟨D.encode x,h.layout.legal hx,by rwa [h.layout.extract x hx,h.values x hx]⟩
  rintro ⟨p,hp,hq⟩
  exact ⟨D.read p,hp.2.2,by rwa [← h.observes hp]⟩

assert_kernel_only Realizes.fiber_rate
assert_kernel_only Realizes.query

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
