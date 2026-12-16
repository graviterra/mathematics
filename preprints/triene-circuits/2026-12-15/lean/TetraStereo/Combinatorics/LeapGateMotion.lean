import TetraStereo.Combinatorics.LeapGateCircuit

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Metric and motion transfer for the compiled chain.
Normal fields carry the maximum of the Euclidean norms. -/

variable {n k m : ℕ} {D : Layout n k} {F : Vec n → Vec m} {v : Fin m → Wire k}

theorem report_lip (h : ∀ i, Aff k (v i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : Field k, Valid p → Valid q →
      ‖report v p - report v q‖ ≤ C*‖p-q‖ := by
  obtain ⟨C,hc,hl⟩ := lips h
  refine ⟨C,hc,fun p q hp hq => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact (hl i).2 p q hp hq _ (norm_nonneg _) (fun j => norm_le_pi_norm (p-q) j)

theorem Layout.Good.read_lip (h : D.Good) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q, Valid p → Valid q →
      ‖D.read p - D.read q‖ ≤ C*‖p-q‖ := report_lip h.input

theorem Layout.Good.encode_lip (h : D.Good) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, Box x → Box y →
      ‖D.encode x - D.encode y‖ ≤ C*‖x-y‖ := by
  obtain ⟨C,hc,hb⟩ := h.correction
  refine ⟨C,hc,fun x y hx hy => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).mpr
  apply hb y hy _ (h.valid hx) _ (norm_nonneg _)
  constructor
  · intro i
    exact ⟨(h.exactRows x hx i).1.trans (norm_nonneg _),
      (h.exactRows x hx i).2.trans (norm_nonneg _)⟩
  intro i
  rw [h.extract x hx,← Real.norm_eq_abs]
  exact norm_le_pi_norm (x-y) i

theorem Layout.Good.bilipschitz (h : D.Good) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x y, Box x → Box y →
      ‖D.encode x - D.encode y‖ ≤ A*‖x-y‖ ∧
      ‖x-y‖ ≤ B*‖D.encode x - D.encode y‖ := by
  obtain ⟨A,ha,h₁⟩ := h.encode_lip
  obtain ⟨B,hb,h₂⟩ := h.read_lip
  refine ⟨A,B,ha,hb,fun x y hx hy => ⟨h₁ x y hx hy,?_⟩⟩
  simpa only [h.extract x hx,h.extract y hy] using h₂ _ _ (h.valid hx) (h.valid hy)

theorem Realizes.correct (h : Realizes D v F) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ x, Box x → ∀ p, Valid p →
      ∀ d : ℝ, 0 ≤ d → D.Test x p d →
        ‖p - D.encode x‖ ≤ K*d ∧ ‖report v p - F x‖ ≤ L*d := by
  obtain ⟨K,hk,hcorr⟩ := h.layout.correction
  obtain ⟨C,hc,hl⟩ := report_lip h.affine
  refine ⟨K,C*K,hk,mul_nonneg hc hk,fun x hx p hp d hd ht => ?_⟩
  have e : ‖p - D.encode x‖ ≤ K*d :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hk hd)).mpr (hcorr x hx p hp d hd ht)
  refine ⟨e,?_⟩
  rw [← h.values x hx,mul_assoc]
  exact (hl _ _ hp (h.layout.valid hx)).trans (mul_le_mul_of_nonneg_left e hc)

def Layout.Legal (D : Layout n k) (p : Field k) :=
  Valid p ∧ D.Rows p 0 ∧ Box (D.read p)

theorem Layout.Good.legal (h : D.Good) {x : Vec n} (hx : Box x) :
    D.Legal (D.encode x) :=
  ⟨h.valid hx,h.exactRows x hx,by rw [h.extract x hx]; exact hx⟩

theorem Layout.Good.reconstruct (h : D.Good) {p : Field k} (hp : D.Legal p) :
    D.encode (D.read p) = p :=
  ((h.unique hp.2.2 p).mp ⟨hp.1,hp.2.1,rfl⟩).symm

theorem Realizes.observes (h : Realizes D v F) {p : Field k} (hp : D.Legal p) :
    report v p = F (D.read p) := by
  rw [← h.values _ hp.2.2,h.layout.reconstruct hp]

/-- The predicate may compare the entire pair of trajectories, including
endpoints and rates, with arbitrary common time parameter and time domain. -/
theorem Realizes.motion (h : Realizes D v F) {T : Type} [TopologicalSpace T]
    (I : Set T) (Q : (T → Vec n) → (T → Vec m) → Prop) :
    (∃ x : T → Vec n, ContinuousOn x I ∧ (∀ t, Box (x t)) ∧ Q x (F ∘ x)) ↔
    (∃ p : T → Field k, ContinuousOn p I ∧ (∀ t, D.Legal (p t)) ∧
      Q (D.read ∘ p) (report v ∘ p)) := by
  constructor
  · rintro ⟨x,hx,hb,hq⟩
    refine ⟨D.encode ∘ x,h.layout.continuous.comp_continuousOn hx,
      fun t => h.layout.legal (hb t),?_⟩
    have hd : D.read ∘ D.encode ∘ x = x := funext fun t => h.layout.extract _ (hb t)
    have hv : report v ∘ D.encode ∘ x = F ∘ x := funext fun t => h.values _ (hb t)
    rw [hd,hv]
    exact hq
  rintro ⟨p,hp,hb,hq⟩
  refine ⟨D.read ∘ p,h.layout.read_continuous.comp_continuousOn hp,
    fun t => (hb t).2.2,?_⟩
  have hv : report v ∘ p = F ∘ D.read ∘ p := funext fun t => h.observes (hb t)
  rw [← hv]
  exact hq

assert_kernel_only Layout.Good.bilipschitz
assert_kernel_only Realizes.correct
assert_kernel_only Realizes.motion

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
