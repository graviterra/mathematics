import TetraStereo.Combinatorics.LeapJetOrder

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! # The same connected circuit over the reals and to every formal order

The affine row syntax, scale choices, ring count and reference are
independent of the base algebra and order. The local branch is selected
by reduction to the reference, with no ordering on formal coefficients. -/

variable {n k m b : ℕ} {s : System n k}
variable {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]

theorem System.Regular.reflect (h : s.Regular) (φ : R →ₐ[ℚ] B) (x y : Fin n → R)
    (hx : nilVec x) (hy : nilVec y) :
    specialize φ (h.lift x hx) = specialize φ (h.lift y hy) ↔ φ ∘ x = φ ∘ y := by
  have h₁ := (h.lift_spec hx).map φ
  have h₂ := (h.lift_spec hy).map φ
  constructor
  · intro e
    exact h₁.2.symm.trans ((congrArg s.read e).trans h₂.2)
  intro e
  exact (h.solve (hx.specialize φ)).unique h₁ ⟨h₂.1,h₂.2.trans e.symm⟩

theorem all_orders {F : Vec n → Vec m} (c : Circuit n b F) :
    ∃ t : Script n m b, ∃ D : Layout n (n+2*b), ∃ s : System n (n+2*b),
      ∃ v : Fin m → Row (n+2*b),
      t.run = F ∧ Correct t D s v ∧
      Realizes D (fun i => realWire (v i)) F ∧
      (∀ p, (((∀ i, ‖p i‖ = 1) ∧ D.Rows p 0) ↔ s.Equations (scaled ∘ p)) ∧
        D.read p = s.read (scaled ∘ p) ∧
        report (fun i => realWire (v i)) p = output v (scaled ∘ p)) ∧
      (∀ {A : Type} [CommRing A] [Algebra ℚ A] (x : Fin n → A) (z : Fin m → A),
        (nilVec x ∧ t.run x = z) ↔ ∃! p, s.Fiber x p ∧ output v p = z) ∧
      (∀ {A : Type} [CommRing A] [Algebra ℚ A] (I : Ideal A) {N : ℕ} (hN : 0 < N)
        (x : Fin n → Stage I N) (z : Fin m → Stage I N),
        (reduction I hN ∘ x = 0 ∧ t.run x = z) ↔
          ∃! p, s.Equations p ∧ specialize (reduction I hN) p = origin (A ⧸ I) (n+2*b) ∧
            s.read p = x ∧ output v p = z) := by
  obtain ⟨t,rfl⟩ := script_of_circuit c
  obtain ⟨D,s,v,h⟩ := t.compile
  exact ⟨t,D,s,v,rfl,h,h.real,
    fun p => ⟨h.coeff.equations p,h.coeff.read p,scaled_output p v⟩,
    fun x z => h.fiber_iff x z,fun I _ hN x z => h.order I hN x z⟩

assert_kernel_only all_orders
assert_kernel_only Correct.jet
assert_kernel_only Correct.compatible
assert_kernel_only System.Regular.reflect
assert_kernel_only System.Regular.lift_natural
assert_kernel_only Correct.formal_query
assert_kernel_only System.Regular.equiv
assert_kernel_only origin_real
assert_kernel_only scaled_chart
assert_kernel_only scaled_inverse
assert_kernel_only unscaled_inverse

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
