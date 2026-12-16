import TetraStereo.Combinatorics.LeapGateResults
import Mathlib.RingTheory.Nilpotent.Basic

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! The local square gate over a commutative rational algebra.
The scaled coordinates are c = 5p₀/3, u = a(p) and v = b(p).
The congruence to (1,0,1) is modulo nilpotent elements, with no signs. -/

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem unit_num (R : Type) [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : 0 < n) :
    IsUnit (n:R) := by
  have h : IsUnit (n:ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
  simpa only [map_natCast] using h.map (algebraMap ℚ R)

omit [Algebra ℚ R] in
theorem nil_add {x y : R} (hx : IsNilpotent x) (hy : IsNilpotent y) :
    IsNilpotent (x+y) := (Commute.all _ _).isNilpotent_add hx hy

omit [Algebra ℚ R] in
theorem nil_mul {x : R} (hx : IsNilpotent x) (y : R) :
    IsNilpotent (y*x) := (Commute.all _ _).isNilpotent_mul_left hx

theorem square_unique {x y : R} (hx : IsNilpotent (x-1)) (hy : IsNilpotent (y-1))
    (e : x^2=y^2) : x=y := by
  have h₂ : IsUnit (2:R) := by simpa using unit_num R 2 (by decide)
  have hu : IsUnit (x+y) := by
    rw [show x+y = 2 + ((x-1)+(y-1)) by ring]
    exact (nil_add hx hy).isUnit_add_left_of_commute h₂ (Commute.all _ _)
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp (by rw [← sq_sub_sq,e,sub_self]))

/-- A Newton correction squares the error. The power needed to
annihilate that error drops by at least one, down to exact equality. -/
theorem improve (z : R) (n : ℕ) (u : R) (hu : IsNilpotent (u-1))
    (he : (z-u^2)^(n+1) = 0) : ∃ v : R, IsNilpotent (v-1) ∧ v^2 = z := by
  induction n generalizing u with
  | zero =>
    rw [pow_one] at he
    exact ⟨u,hu,(sub_eq_zero.mp he).symm⟩
  | succ n ih =>
    have h₂ : IsUnit (2:R) := by simpa using unit_num R 2 (by decide)
    have h : IsUnit u := by simpa using hu.isUnit_add_one
    obtain ⟨r,hr⟩ := (h₂.mul h).exists_right_inv
    have hn : IsNilpotent (z-u^2) := ⟨_,he⟩
    apply ih (u+r*(z-u^2))
    · rw [add_sub_right_comm]
      exact nil_add hu (nil_mul hn r)
    have e : z-(u+r*(z-u^2))^2 = -r^2 * (z-u^2)^2 := by
      linear_combination -(z-u^2) * hr
    rw [e,mul_pow,← pow_mul,pow_eq_zero_of_le (show n+1+1 ≤ 2*(n+1) by omega) he,mul_zero]

theorem sqrt_one {x : R} (hx : IsNilpotent x) :
    ∃! v : R, IsNilpotent (v-1) ∧ v^2 = 1-x^2 := by
  have hn : IsNilpotent ((1-x^2)-1) := by
    rw [sub_right_comm,sub_self,zero_sub,pow_two]
    exact (nil_mul hx x).neg
  obtain ⟨n,e⟩ := hn
  obtain ⟨v,hv,ev⟩ := improve (1-x^2) n 1 (by rw [sub_self]; exact IsNilpotent.zero)
    (by rw [one_pow,pow_succ,e,zero_mul])
  exact ⟨v,⟨hv,ev⟩,fun _ hu => square_unique hu.1 hv (hu.2.trans ev.symm)⟩

@[ext] structure Frame (R : Type) where
  c : R
  u : R
  v : R

namespace Frame

def input (p : Frame R) := p.c * p.u
def square (p : Frame R) := p.u^2

structure Local (p : Frame R) : Prop where
  unit : 9*p.c^2 + 16*(p.u^2 + p.v^2) = 25
  axis : p.c^2 = 1
  near_c : IsNilpotent (p.c-1)
  near_u : IsNilpotent p.u
  near_v : IsNilpotent (p.v-1)

variable {p : Frame R}

theorem Local.fixed (hp : p.Local) : p.c = 1 :=
  square_unique hp.near_c (by rw [sub_self]; exact IsNilpotent.zero) (by rw [hp.axis,one_pow])

theorem Local.input_eq (hp : p.Local) : p.input = p.u := by
  rw [input,hp.fixed,one_mul]

theorem Local.square_eq (hp : p.Local) : p.square = p.input^2 := by
  rw [hp.input_eq,square]

theorem Local.circle (hp : p.Local) : p.v^2 = 1-p.u^2 := by
  have h : IsUnit (16:R) := by simpa using unit_num R 16 (by decide)
  apply h.mul_left_cancel
  linear_combination hp.unit - 9 * hp.axis

theorem unique {x : R} (hx : IsNilpotent x) : ∃! p : Frame R, p.Local ∧ p.input = x := by
  obtain ⟨v,⟨hv,e⟩,_⟩ := sqrt_one hx
  refine ⟨⟨1,x,v⟩,⟨⟨?_,one_pow _,?_,hx,hv⟩,one_mul _⟩,?_⟩
  · change 9*(1:R)^2 + 16*(x^2+v^2)=25
    rw [e]
    ring
  · change IsNilpotent ((1:R)-1)
    rw [sub_self]
    exact IsNilpotent.zero
  rintro p ⟨hp,hx'⟩
  have eq := hp.input_eq.symm.trans hx'
  exact Frame.ext hp.fixed eq (square_unique hp.near_v hv (by rw [hp.circle,eq,e]))

end Frame

assert_kernel_only sqrt_one
assert_kernel_only Frame.unique

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
