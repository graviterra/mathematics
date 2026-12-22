import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesMajority

/-! # Division-free certificates for the two parities -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended


theorem odd_certificate {a b c X Y Z D v w u : ℝ}
    (ha : 0 < a) (ht : a < 1)
    (h0 : 1 - 4*a*X = 0)
    (h1 : 1 - 3*a*Y - c*X = 0)
    (h2 : 1 - 3*a*Z - b*X = 0)
    (h3 : 1 - 2*a*D - b*Y - c*Z = 0)
    (h4 : 3 + 2*(1-a)*X + (1-b)*Z + (1-c)*Y - 2*a*v = 0)
    (h5 : 3 + 3*(1-a)*Y + (1-b)*D - a*w - c*v = 0)
    (h6 : 3 + 3*(1-a)*Z + (1-c)*D - a*u - b*v = 0)
    (h7 : 3 + 4*(1-a)*D - b*w - c*u = 0)
    (h8 : 5 + 4*(1-a)*v + (1-b)*u + (1-c)*w = 0) :
    (a-b)*(a-c)*(6*a^2 - 2*a*b - 2*a*c + 12*a + b^2 - b + c^2 - c) = 0 ∧ ¬ (b = a ∧ c = a) := by
  constructor
  · linear_combination
      (-b*c*(8*a^2 - 8*a - b^2 + b - c^2 + c))*h0 +
      (a*b*(10*a^2 - 10*a - b^2 + b - 3*c^2 + 3*c))*h1 +
      (a*c*(10*a^2 - 10*a - 3*b^2 + 3*b - c^2 + c))*h2 -
      (3*a^2*(4*a^2 - 4*a - b^2 + b - c^2 + c))*h3 +
      (6*a^2*b*c)*h4 - (6*a^3*b)*h5 - (6*a^3*c)*h6 + (6*a^4)*h7
  rintro ⟨rfl,rfl⟩
  have ps : 0 < 4*X + 6*Y + 6*Z + 4*D := by
    apply pos_of_mul_pos_right _ ha.le
    linarith only [h0,h1,h2,h3]
  have pu : 0 < 4*v + w + u := by
    apply pos_of_mul_pos_right _ ha.le
    linarith only [h4,h5,h6,h7,mul_pos (sub_pos.mpr ht) ps]
  linarith only [h8,mul_pos (sub_pos.mpr ht) pu]

theorem even_certificate {a b c R M N F H : ℝ}
    (h0 : 2 - 3*a*R = 0)
    (h1 : 2 - 2*a*M - c*R = 0)
    (h2 : 2 - 2*a*N - b*R = 0)
    (h3 : 2 - a*F - b*M - c*N = 0)
    (h4 : 4 + 3*(1-a)*R + (1-b)*N + (1-c)*M - a*H = 0)
    (h5 : 4 + 4*(1-a)*N + (1-c)*F - b*H = 0)
    (h6 : 4 + 4*(1-a)*M + (1-b)*F - c*H = 0) :
    (a-b)*(2*a*b + 6*a*c - 18*a - b^2 + b - 3*c^2 + 3*c) = 0 ∧
    (a-c)*(6*a*b + 2*a*c - 18*a - 3*b^2 + 3*b - c^2 + c) = 0 := by
  constructor
  · linear_combination
      (-b*(10*a^2 - 10*a - b^2 + b - 3*c^2 + 3*c)/2)*h0 - (3*a*b*(c-1))*h1 +
      (3*a*(4*a^2 - 4*a - b^2 + b - c^2 + c)/2)*h2 +
      (3*a^2*(c-1))*h3 + (3*a^2*b)*h4 - (3*a^3)*h5
  · linear_combination
      (-c*(10*a^2 - 10*a - 3*b^2 + 3*b - c^2 + c)/2)*h0 +
      (3*a*(4*a^2 - 4*a - b^2 + b - c^2 + c)/2)*h1 - (3*a*c*(b-1))*h2 +
      (3*a^2*(b-1))*h3 + (3*a^2*c)*h4 - (3*a^3)*h6

theorem final_certificate {a b c : ℝ} (ha : 0 < a) (ht : a < 1)
    (hb : b < 1) (hc : c < 1) (hs : 1 < 4*a + b + c)
    (ho : (a-b)*(a-c)*(6*a^2 - 2*a*b - 2*a*c + 12*a + b^2 - b + c^2 - c) = 0 ∧ ¬ (b = a ∧ c = a))
    (he : (a-b)*(2*a*b + 6*a*c - 18*a - b^2 + b - 3*c^2 + 3*c) = 0 ∧
      (a-c)*(6*a*b + 2*a*c - 18*a - 3*b^2 + 3*b - c^2 + c) = 0) : False := by
  have one (x : ℝ) (hx : x < 1) (s : 1 < 5*a + x)
      (e : 3*a^2 + 2*a*x - 15*a - x^2 + x = 0) : False := by
    nlinarith [mul_pos ha (sub_pos.mpr ht),mul_pos ha (sub_pos.mpr hx),sq_nonneg (1-x)]
  by_cases ab : a = b
  · subst b
    apply one c hc (by linarith)
    have p := (mul_eq_zero.mp he.2).resolve_left (sub_ne_zero.mpr
      (fun e => ho.2 ⟨rfl,e.symm⟩))
    linarith
  have x := (mul_eq_zero.mp he.1).resolve_left (sub_ne_zero.mpr ab)
  by_cases ac : a = c
  · subst c
    exact one b hb (by linarith) (by linarith)
  have y := (mul_eq_zero.mp he.2).resolve_left (sub_ne_zero.mpr ac)
  have l := (mul_eq_zero.mp ho.1).resolve_left (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac))
  nlinarith only [l,x,y,ha,sq_nonneg a]

assert_kernel_only odd_certificate
assert_kernel_only even_certificate
assert_kernel_only final_certificate
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended
end
