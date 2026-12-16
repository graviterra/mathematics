import TetraStereo.Combinatorics.LeapJetNatural

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! The real structural equalities in normalized coordinates.
The polynomial equations are retained under base change. Carrier
inequalities are only interpreted over the reals. -/

variable {n k m : ℕ}

def scaled (p : V) : Frame ℝ := ⟨5/3*p 0,a p,b p⟩

def unscaled (y : Frame ℝ) : V := WithLp.toLp 2
  ![(3/5 : ℝ)*y.c, (4/25 : ℝ)*(-4*y.u+3*y.v), (4/25 : ℝ)*(3*y.u+4*y.v)]

theorem scaled_inverse (p : V) : unscaled (scaled p) = p := by
  ext i
  fin_cases i <;> norm_num [unscaled,scaled,a,b,Matrix.cons_val_two] <;> ring!

theorem unscaled_inverse (p : Frame ℝ) : scaled (unscaled p) = p := by
  apply Frame.ext <;> norm_num [unscaled,scaled,a,b,Matrix.cons_val_two] <;> ring

theorem scaled_chart (t : ℝ) :
    scaled (chart t) = ⟨1,t,√(1-t^2)⟩ := by
  simp only [scaled,chart_zero,chart_a,chart_b]
  norm_num

theorem scaled_unit (p : V) : ‖p‖ = 1 ↔
    9*(scaled p).c^2 + 16*((scaled p).u^2 + (scaled p).v^2) = 25 := by
  simp only [scaled]
  have e := frame_norm p
  constructor
  · intro h
    rw [h] at e
    linarith
  intro h
  nlinarith [norm_nonneg p]

theorem scaled_axis (i : Fin k) (p : V) :
    H (Chain.observed i p) = 9/25 ↔ (scaled p).c^2 = 1 := by
  rw [Chain.observed_eq,H_measured]
  simp only [scaled]
  constructor <;> intro h <;> linarith

theorem scaled_input (i : Fin k) (p : V) :
    X (Chain.observed i p) = (scaled p).input := by
  rw [Chain.observed_eq,X_measured]
  rfl

theorem scaled_square (i : Fin k) (p : V) :
    S (Chain.observed i p) = (scaled p).square := by
  rw [Chain.observed_eq,S_measured]
  rfl

theorem scaled_row (p : Field k) (w : Row k) :
    realWire w (obs p) = applyRow (scaled ∘ p) w := by
  have e : readings (obs p) = values (scaled ∘ p) := by
    funext ⟨i,d⟩
    cases d
    · exact scaled_square i _
    exact scaled_input i _
  rw [realWire,e,applyRow]

theorem scaled_output (p : Field k) (v : Fin m → Row k) :
    report (fun i => realWire (v i)) p = output v (scaled ∘ p) :=
  funext fun i => scaled_row p (v i)

namespace System

variable {s : System n k} {D : Layout n k} {R : Type} [CommRing R] [Algebra ℚ R]

def Equations (s : System n k) (p : Sites R k) :=
  ∀ i, 9*(p i).c^2 + 16*((p i).u^2 + (p i).v^2) = 25 ∧
    (p i).c^2 = 1 ∧ (p i).input = applyRow p (s.drive i)

def Near (p : Sites R k) :=
  ∀ i, IsNilpotent ((p i).c-1) ∧ IsNilpotent (p i).u ∧ IsNilpotent ((p i).v-1)

theorem fits_iff (p : Sites R k) : s.Fits p ↔ Near p ∧ s.Equations p := by
  constructor
  · rintro ⟨h,e⟩
    exact ⟨fun i => ⟨(h i).near_c,(h i).near_u,(h i).near_v⟩,
      fun i => ⟨(h i).unit,(h i).axis,e i⟩⟩
  rintro ⟨h,e⟩
  exact ⟨fun i => ⟨(e i).1,(e i).2.1,(h i).1,(h i).2.1,(h i).2.2⟩,fun i => (e i).2.2⟩

theorem Matches.read (h : s.Matches D) (p : Field k) :
    D.read p = s.read (scaled ∘ p) := by
  funext i
  rw [Layout.read,h.1,scaled_row]
  rfl

theorem Matches.equations (h : s.Matches D) (p : Field k) :
    ((∀ i, ‖p i‖ = 1) ∧ D.Rows p 0) ↔ s.Equations (scaled ∘ p) := by
  have e (i) :
      (|H (obs p i)-9/25| ≤ 0 ∧ |X (obs p i)-D.drive i (obs p)| ≤ 0) ↔
      ((scaled (p i)).c^2 = 1 ∧ (scaled (p i)).input = applyRow (scaled ∘ p) (s.drive i)) := by
    rw [abs_nonpos_iff,abs_nonpos_iff,sub_eq_zero,sub_eq_zero,h.2,scaled_row]
    exact and_congr (scaled_axis i _) (by rw [← scaled_input i]; rfl)
  constructor
  · rintro ⟨hu,hr⟩
    exact fun i => ⟨(scaled_unit _).mp (hu i),(e i).mp (hr i)⟩
  intro hp
  exact ⟨fun i => (scaled_unit _).mpr (hp i).1,fun i => (e i).mpr (hp i).2⟩

end System

assert_kernel_only scaled_inverse
assert_kernel_only unscaled_inverse
assert_kernel_only scaled_output
assert_kernel_only System.fits_iff
assert_kernel_only System.Matches.read
assert_kernel_only System.Matches.equations

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
