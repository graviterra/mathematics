import Mathlib.Tactic.NoncommRing

/-!
# Graviterra — a change of basis that agreement half the vectors

The two visible operators on a pair are 1 and 2. The two generic ones
are U and U+1. A square-zero correction to the identity conjugates the
second pair into exact agreement with the first on the diagonal.
-/

namespace Graviterra.ProbabilityPlane
variable {R : Type} [Ring R] {r f t : R}

def correction (r f t : R) := t * ((1+f) - ((1+f)*r + (1+f)*r))

def increment (r f t : R) :=
  (1+correction r f t) * (1+r+t) * (1-correction r f t) - (1+r)

structure Exchange (r f t : R) : Prop where
  proj : r*r = r
  flip : f*f = 1
  swap : f*r = (1-r)*f
  shift : Commute t f

namespace Exchange
variable (h : Exchange r f t)
include h

theorem squeeze : (1+f)*r*(1+f) = 1+f := by
  rw [add_mul,one_mul,h.swap,add_mul,mul_assoc (1-r),mul_add f 1 f,mul_one,h.flip]
  noncomm_ring

theorem diagonal : correction r f t * (1+f) = 0 := by
  have e : (1+f)*(1+f) = (1+f)+(1+f) := by
    rw [add_mul,one_mul,mul_add f,mul_one,h.flip]
    rw [add_comm f 1]
  rw [correction,mul_assoc,sub_mul,e,add_mul,h.squeeze,sub_self,mul_zero]

theorem right : correction r f t * r * (1+f) = -(t * (1+f)) := by
  rw [correction,mul_assoc t,sub_mul,add_mul (_*r) (_*r) r,mul_assoc (1+f) r r,h.proj,
    mul_assoc t,sub_mul,add_mul (_*r) (_*r) (1+f),h.squeeze]
  noncomm_ring

theorem vanishes : correction r f t * (t*(1+f)) = 0 := by
  rw [((Commute.one_right t).add_right h.shift).eq,← mul_assoc,h.diagonal,zero_mul]

theorem square : correction r f t * correction r f t = 0 := by
  conv => lhs; rhs; unfold correction
  rw [mul_sub,mul_add t (_*r) (_*r),← mul_assoc t,mul_sub,h.vanishes,mul_add _ (_*r) (_*r),← mul_assoc,h.vanishes,
    zero_mul,add_zero,sub_zero]

theorem agreement : increment r f t * (1+f) = 0 := by
  have a : correction r f t * ((1+r+t)*(1+f)) = -(t*(1+f)) := by
    rw [add_mul,add_mul,one_mul,mul_add,mul_add,h.diagonal,h.vanishes,← mul_assoc,h.right]
    simp
  rw [increment,sub_mul,mul_assoc _ (1-_) (1+f),sub_mul,h.diagonal,one_mul,sub_zero,
    mul_assoc,add_mul,one_mul,a,add_mul (1+r) t]
  abel

theorem anti : increment r f t * f = -increment r f t := by
  have e := h.agreement
  rw [mul_add,mul_one] at e
  exact eq_neg_of_add_eq_zero_right e

theorem factor {x y : R} (e : f*x = y*f) : increment r f t * (x+y) =
    increment r f t * x * (1-f) := by
  have b : increment r f t * x * f = -(increment r f t * y) := by
    calc
      _ = -(increment r f t * f * x * f) := by rw [h.anti,neg_mul,neg_mul,neg_neg]
      _ = _ := by rw [mul_assoc _ f x,e,mul_assoc,mul_assoc y,h.flip,mul_one]
  rw [mul_sub,mul_one,b,sub_neg_eq_add,mul_add]

end Exchange

#print axioms Exchange.squeeze
#print axioms Exchange.diagonal
#print axioms Exchange.right
#print axioms Exchange.vanishes
#print axioms Exchange.square
#print axioms Exchange.agreement
#print axioms Exchange.anti
#print axioms Exchange.factor

end Graviterra.ProbabilityPlane
