import TetraStereo.Gaussian.ProbabilityPlanePair

/-!
# Graviterra — localizing the change of basis to the generic summand

The visible correction q vanishes on the summand e. The idempotent e
commutes with the transformations used in the change of basis.
-/

namespace Graviterra.ProbabilityPlane
variable {R : Type} [Ring R] {b n t w e q r f : R}

def plain (r t q e : R) := 1+r+q+t*e

def arranged (r f t q e : R) := 1+r+q+increment r f t*e

theorem invert (h : n*n = 0) : (1+n)*(1-n) = 1 ∧ (1-n)*(1+n) = 1 := by
  constructor
  · rw [add_mul,one_mul,mul_sub,mul_one,h]
    abel
  rw [sub_mul,one_mul,mul_add,mul_one,h]
  abel

theorem intertwine (h : n*n = 0) (eqn : w = (1+n)*(b+t)*(1-n)-b) :
    (1+n)*(b+t) = (b+w)*(1+n) := by
  rw [eqn,add_sub_cancel, mul_assoc _ (1-n), (invert h).2, mul_one]

theorem localize (a : (1+n)*(b+t) = (b+w)*(1+n)) (p : e*e = e)
    (x : Commute e b) (y : Commute e n) (z : Commute e t)
    (l : e*q = 0) (k : q*n*e = 0) :
    (1+n*e)*(b+q+t*e) = (b+q+w*e)*(1+n*e) := by
  have h : n*e*(b+q+t*e) = n*(b+t)*e := by
    rw [mul_assoc,mul_add e,mul_add e,x.eq,l,add_zero,← mul_assoc e t,z.eq,mul_assoc t,p,
      ← add_mul,mul_assoc]
  have g : (b+q+w*e)*(n*e) = (b+w)*n*e := by
    rw [add_mul,add_mul,mul_assoc w,← mul_assoc e n,y.eq,mul_assoc n,p,
      ← mul_assoc q n e,k,add_zero,← add_mul,mul_assoc]
  rw [add_mul,one_mul,h,mul_add (b+q+w*e),mul_one,g]
  have d := congrArg (· * e) a
  change (1+n)*(b+t)*e = (b+w)*(1+n)*e at d
  rw [add_mul,one_mul,mul_add (b+w),mul_one,add_mul,add_mul,add_mul (b+w) ((b+w)*n),
    add_mul b w e] at d
  exact sub_eq_zero.mp (by
    calc
      _ = (b*e+t*e+n*(b+t)*e) - (b*e+w*e+(b+w)*n*e) := by abel
      _ = 0 := by rw [d,sub_self])

namespace Exchange
variable (h : Exchange r f t) (p : e*e = e) (x : Commute e r)
    (y : Commute e f) (z : Commute e t)

include x y z in
theorem fixed : Commute e (correction r f t) :=
  z.mul_right (((Commute.one_right e).add_right y).sub_right
    ((((Commute.one_right e).add_right y).mul_right x).add_right
      (((Commute.one_right e).add_right y).mul_right x)))

include h p x y z

theorem inverse : (1+correction r f t*e)*(1-correction r f t*e) = 1 ∧
    (1-correction r f t*e)*(1+correction r f t*e) = 1 := by
  apply invert
  rw [mul_assoc,← mul_assoc e,(fixed x y z).eq,mul_assoc _ e e,p,
    ← mul_assoc,h.square,zero_mul]

theorem change (l : e*q = 0) (k : q*e = 0) :
    (1+correction r f t*e)*plain r t q e =
      arranged r f t q e*(1+correction r f t*e) := by
  apply localize (intertwine h.square rfl) p ((Commute.one_right _).add_right x)
    (fixed x y z) z l
  rw [mul_assoc,← (fixed x y z).eq,← mul_assoc,k,zero_mul]

end Exchange

#print axioms invert
#print axioms intertwine
#print axioms localize
#print axioms Exchange.fixed
#print axioms Exchange.inverse
#print axioms Exchange.change

end Graviterra.ProbabilityPlane
