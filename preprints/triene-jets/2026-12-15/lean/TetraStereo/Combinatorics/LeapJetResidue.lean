import TetraStereo.Combinatorics.LeapJetBridge

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Fixing the reference modulo an arbitrary ideal of nilpotent elements.
Using a ring map here also covers nonreduced residue algebras. -/

variable {n k m b : ℕ} {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
variable {t : Script n m b} {D : Layout n k} {s : System n k} {v : Fin m → Row k}

def origin (R : Type) [Zero R] [One R] (k : ℕ) : Sites R k := fun _ => ⟨1,0,1⟩

theorem origin_real (k : ℕ) : scaled ∘ refField k = origin ℝ k := by
  funext i
  simp [refField,scaled_chart,origin]

theorem origin_row (w : Row k) :
    applyRow (origin R k) w = algebraMap ℚ R w.base := by
  have e : values (origin R k) = 0 := by
    funext ⟨i,b⟩
    cases b <;> simp [values,origin,Frame.input,Frame.square]
  rw [applyRow,e,Term.eval_zero]

theorem Correct.base (h : Correct t D s v) :
    (∀ i, (s.input i).base = 0) ∧ (∀ j, (s.drive j).base = 0) := by
  have hx : Box (0 : Vec n) := fun _ => by simp
  have e := h.real.layout.extract _ hx
  have f := h.real.layout.exactRows _ hx
  rw [h.real.layout.center] at e f
  constructor
  · intro i
    have he := congrFun e i
    rw [Layout.read,h.coeff.1,real_base] at he
    exact Rat.cast_eq_zero.mp he
  intro j
  have h' := (f j).2
  rw [abs_nonpos_iff,sub_eq_zero,h.coeff.2,real_base,obs_apply] at h'
  simp only [refField,chart_X] at h'
  exact Rat.cast_eq_zero.mp h'.symm

theorem Correct.origin_fiber (h : Correct t D s v) : s.Fiber 0 (origin R k) := by
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
  · constructor
    · simp only [origin]; ring
    · exact one_pow _
    · simp only [origin,sub_self]; exact IsNilpotent.zero
    · exact IsNilpotent.zero
    simp only [origin,sub_self]
    exact IsNilpotent.zero
  · rw [origin_row,h.base.2,map_zero]
    simp [Frame.input,origin]
  funext i
  rw [System.read,output,origin_row,h.base.1,map_zero]
  rfl

theorem Correct.residue (h : Correct t D s v) (φ : R →ₐ[ℚ] B)
    {p : Sites R k} (hp : s.Fits p) :
    specialize φ p = origin B k ↔ φ ∘ s.read p = 0 := by
  have h0 : nilVec (0 : Fin n → B) := fun _ => IsNilpotent.zero
  have e : s.read (specialize φ p) = φ ∘ s.read p := output_specialize φ p _
  constructor
  · intro h'
    rw [← e,h']
    exact h.origin_fiber.2
  intro g
  exact (h.regular.solve h0).unique ⟨hp.map φ,e.trans g⟩ h.origin_fiber

theorem nil_kernel_near (φ : R →ₐ[ℚ] B) (hφ : ∀ a, φ a = 0 → IsNilpotent a)
    {p : Sites R k} (hp : specialize φ p = origin B k) : System.Near p := by
  intro i
  have e := congrFun hp i
  have hc : φ (p i).c = 1 := congrArg Frame.c e
  have hu : φ (p i).u = 0 := congrArg Frame.u e
  have hv : φ (p i).v = 1 := congrArg Frame.v e
  exact ⟨hφ _ (by rw [map_sub,hc,map_one,sub_self]),hφ _ hu,
    hφ _ (by rw [map_sub,hv,map_one,sub_self])⟩

theorem Correct.lift_residue (h : Correct t D s v) (φ : R →ₐ[ℚ] B)
    (hφ : ∀ a, φ a = 0 → IsNilpotent a) (x : Fin n → R) (z : Fin m → R) :
    (φ ∘ x = 0 ∧ t.run x = z) ↔
      ∃! p, s.Equations p ∧ specialize φ p = origin B k ∧
        s.read p = x ∧ output v p = z := by
  constructor
  · rintro ⟨hx,rfl⟩
    have hn : nilVec x := fun i => hφ _ (congrFun hx i)
    obtain ⟨p,⟨hp,he⟩,hu⟩ := h.regular.solve hn
    refine ⟨p,⟨((System.fits_iff _).mp hp).2,(h.residue φ hp).mpr (by rwa [he]),he,
      by rw [h.formal hp,he]⟩,?_⟩
    rintro q ⟨he,hq,hr,_⟩
    exact hu q ⟨(System.fits_iff _).mpr ⟨nil_kernel_near φ hφ hq,he⟩,hr⟩
  rintro ⟨p,⟨he,hp,rfl,rfl⟩,_⟩
  have hb : s.Fits p := (System.fits_iff _).mpr ⟨nil_kernel_near φ hφ hp,he⟩
  exact ⟨(h.residue φ hb).mp hp,(h.formal hb).symm⟩

assert_kernel_only Correct.lift_residue
assert_kernel_only Correct.origin_fiber
assert_kernel_only origin_real

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
