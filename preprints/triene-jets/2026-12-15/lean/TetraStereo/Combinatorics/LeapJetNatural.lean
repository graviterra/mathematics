import TetraStereo.Combinatorics.LeapJetCompiler

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Formal lifts commute with all rational algebra maps, in particular
the maps that lower a truncation order. No nilpotent element is ordered. -/

variable {n k m b : ℕ}
variable {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]

def specialize (φ : R →ₐ[ℚ] B) (p : Sites R k) : Sites B k :=
  fun i => ⟨φ (p i).c,φ (p i).u,φ (p i).v⟩

theorem nilVec.specialize {x : Fin n → R} (hx : nilVec x) (φ : R →ₐ[ℚ] B) :
    nilVec (φ ∘ x) := fun i => (hx i).map φ

theorem values_specialize (φ : R →ₐ[ℚ] B) (p : Sites R k) :
    values (specialize φ p) = φ ∘ values p := by
  funext ⟨j,d⟩
  cases d <;> simp [values,specialize,Frame.input,Frame.square]

theorem row_specialize (φ : R →ₐ[ℚ] B) (p : Sites R k) (w : Row k) :
    applyRow (specialize φ p) w = φ (applyRow p w) := by
  simp only [applyRow,values_specialize,Term.eval_map]

theorem output_specialize (φ : R →ₐ[ℚ] B) (p : Sites R k) (v : Fin m → Row k) :
    output v (specialize φ p) = φ ∘ output v p :=
  funext fun i => row_specialize φ p (v i)

namespace System

variable {s : System n k} {p : Sites R k} {x : Fin n → R}

theorem Fits.map (hp : s.Fits p) (φ : R →ₐ[ℚ] B) : s.Fits (specialize φ p) := by
  constructor
  · intro i
    have h := hp.1 i
    constructor
    · simpa only [specialize,map_add,map_mul,map_pow,map_ofNat] using congrArg φ h.unit
    · simpa only [specialize,map_pow,map_one] using congrArg φ h.axis
    · simpa only [specialize,map_sub,map_one] using h.near_c.map φ
    · exact h.near_u.map φ
    simpa only [specialize,map_sub,map_one] using h.near_v.map φ
  intro i
  rw [row_specialize,← hp.2 i]
  simp only [specialize,Frame.input,map_mul]

theorem Fiber.map (hp : s.Fiber x p) (φ : R →ₐ[ℚ] B) :
    s.Fiber (φ ∘ x) (specialize φ p) := by
  refine ⟨hp.1.map φ,?_⟩
  rw [read,output_specialize,← read,hp.2]

namespace Regular

variable (h : s.Regular)

def lift (h : s.Regular) (x : Fin n → R) (hx : nilVec x) : Sites R k :=
  Classical.choose (h.solve hx).exists

theorem lift_spec (h : s.Regular) (hx : nilVec x) : s.Fiber x (h.lift x hx) :=
  Classical.choose_spec (h.solve hx).exists

theorem lift_natural (h : s.Regular) (hx : nilVec x) (φ : R →ₐ[ℚ] B) :
    specialize φ (h.lift x hx) = h.lift (φ ∘ x) (hx.specialize φ) :=
  (h.solve (hx.specialize φ)).unique ((h.lift_spec hx).map φ) (h.lift_spec _)

theorem read_lift (h : s.Regular) (hx : nilVec x) : s.read (h.lift x hx) = x :=
  (h.lift_spec hx).2

theorem lift_read (h : s.Regular) (hp : s.Fits p) :
    h.lift (s.read p) (h.localInput hp) = p :=
  (h.solve (h.localInput hp)).unique (h.lift_spec _) ⟨hp,rfl⟩

def equiv (h : s.Regular) (R : Type) [CommRing R] [Algebra ℚ R] :
    {x : Fin n → R // nilVec x} ≃ {p : Sites R k // s.Fits p} where
  toFun x := ⟨h.lift x x.property,(h.lift_spec x.property).1⟩
  invFun p := ⟨s.read p,h.localInput p.property⟩
  left_inv x := Subtype.ext (h.read_lift x.property)
  right_inv p := Subtype.ext (h.lift_read p.property)

end Regular
end System

variable {t : Script n m b} {D : Layout n k} {s : System n k} {v : Fin m → Row k}

theorem Correct.formal_query (h : Correct t D s v) (Q : (Fin n → R) → (Fin m → R) → Prop) :
    (∃ x, nilVec x ∧ Q x (t.run x)) ↔
      ∃ p, s.Fits p ∧ Q (s.read p) (output v p) := by
  constructor
  · rintro ⟨x,hx,hq⟩
    obtain ⟨p,⟨hp,he⟩,_⟩ := h.regular.solve hx
    exact ⟨p,hp,by rwa [h.formal hp,he]⟩
  rintro ⟨p,hp,hq⟩
  exact ⟨s.read p,h.regular.localInput hp,by rwa [← h.formal hp]⟩

theorem Correct.fiber_iff (h : Correct t D s v) (x : Fin n → R) (z : Fin m → R) :
    (nilVec x ∧ t.run x = z) ↔ ∃! p, s.Fiber x p ∧ output v p = z := by
  constructor
  · rintro ⟨hx,rfl⟩
    obtain ⟨p,hp,hu⟩ := h.regular.solve hx
    exact ⟨p,⟨hp,by rw [h.formal hp.1,hp.2]⟩,fun q hq => hu q hq.1⟩
  rintro ⟨p,⟨⟨hp,rfl⟩,rfl⟩,_⟩
  exact ⟨h.regular.localInput hp,(h.formal hp).symm⟩

assert_kernel_only System.Regular.lift_natural
assert_kernel_only System.Regular.equiv
assert_kernel_only Correct.formal_query
assert_kernel_only Correct.fiber_iff

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
