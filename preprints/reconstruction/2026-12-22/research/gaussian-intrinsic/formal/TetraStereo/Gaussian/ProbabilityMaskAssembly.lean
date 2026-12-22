import TetraStereo.Gaussian.ProbabilityMaskAbsorb

/-!
# Graviterra — assembling local isomorphisms into one simultaneous similarity

An arbitrary family of equations can be imposed. On each part the two
actions must agree there with a common action commuting with the local
witnesses. Orthogonal sums then give one intertwiner and its inverse.
-/

namespace Graviterra.ProbabilityMask
variable {R : Type} [Ring R] {D : Subring R} {p q r s f g x y t : R}

theorem Pair.move (h : Pair D p q f g) (l : p*x = t*p) (m : y*q = t*q)
    (c : f*t = t*f) : f*x = y*f := by
  calc
    f*x = f*(p*x) := by rw [← mul_assoc,h.fp]
    _ = t*f := by rw [l,← mul_assoc,c,mul_assoc,h.fp]
    _ = t*q*f := by rw [mul_assoc,h.qf]
    _ = y*f := by rw [← m,mul_assoc,h.qf]

variable {K : Type} {X Y : K → R}

def Joins (D : Subring R) (X Y : K → R) (p q : R) :=
  ∃ f g, Pair D p q f g ∧ ∀ i, f * X i = Y i * f

theorem Link.joins (h : Link D p q) (T : K → R) (l : ∀ i, p * X i = T i * p)
    (m : ∀ i, Y i * q = T i * q) (c : ∀ f ∈ D, ∀ i, f * T i = T i * f) :
    Joins D X Y p q := by
  obtain ⟨f,g,h⟩ := h
  exact ⟨f,g,h,fun i => h.move (l i) (m i) (c f h.f_mem i)⟩

theorem Joins.sum (h : Joins D X Y p q) (k : Joins D X Y r s)
    (a : Separate p r) (b : Separate q s) : Joins D X Y (p+r) (q+s) := by
  obtain ⟨f,g,x,e⟩ := h
  obtain ⟨u,v,y,m⟩ := k
  refine ⟨_,_,x.sum y a b,fun i => ?_⟩
  rw [add_mul,mul_add,e,m]

theorem Joins.global (h : Joins D X Y p q) (a : p = 1) (b : q = 1) :
    ∃ f ∈ D, ∃ g ∈ D, f*g = 1 ∧ g*f = 1 ∧ ∀ i, f * X i = Y i * f := by
  obtain ⟨f,g,x,e⟩ := h
  exact ⟨f,x.f_mem,g,x.g_mem,x.fg.trans b,x.gf.trans a,e⟩

#print axioms Pair.move
#print axioms Link.joins
#print axioms Joins.sum
#print axioms Joins.global

end Graviterra.ProbabilityMask
