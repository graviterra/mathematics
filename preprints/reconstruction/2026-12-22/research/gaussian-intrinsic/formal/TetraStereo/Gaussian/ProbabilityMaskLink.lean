import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Graviterra — isomorphisms of corners inside a chosen ring of maps

The witnesses vanish off the specified corners. Their sums therefore
remain mutual inverses on the sums of orthogonal corners.
-/

namespace Graviterra.ProbabilityMask
variable {R : Type} [Ring R] {D : Subring R} {p q r s f g u v : R}

def Separate (p q : R) := p*q = 0 ∧ q*p = 0

structure Pair (D : Subring R) (p q f g : R) : Prop where
  f_mem : f ∈ D
  g_mem : g ∈ D
  fg : f*g = q
  gf : g*f = p
  fp : f*p = f
  gq : g*q = g

def Link (D : Subring R) (p q : R) := ∃ f g, Pair D p q f g

namespace Pair

theorem symm (h : Pair D p q f g) : Pair D q p g f :=
  ⟨h.g_mem,h.f_mem,h.gf,h.fg,h.gq,h.fp⟩

theorem qf (h : Pair D p q f g) : q*f = f := by
  rw [← h.fg,mul_assoc,h.gf,h.fp]

theorem pg (h : Pair D p q f g) : p*g = g := h.symm.qf

theorem trans (h : Pair D p q f g) (k : Pair D q r u v) : Pair D p r (u*f) (g*v) := by
  refine ⟨D.mul_mem k.f_mem h.f_mem,D.mul_mem h.g_mem k.g_mem,?_,?_,?_,?_⟩
  · rw [mul_assoc,← mul_assoc f,h.fg,k.pg,k.fg]
  · rw [mul_assoc,← mul_assoc v,k.gf,h.qf,h.gf]
  · rw [mul_assoc,h.fp]
  rw [mul_assoc,k.gq]

theorem cross (h : Pair D p q f g) (k : Pair D r s u v) (e : p*r = 0) : f*v = 0 := by
  calc
    f*v = f*p*(r*v) := by rw [h.fp,k.pg]
    _ = 0 := by rw [mul_assoc,← mul_assoc p,e,zero_mul,mul_zero]

theorem sum (h : Pair D p q f g) (k : Pair D r s u v)
    (a : Separate p r) (b : Separate q s) : Pair D (p+r) (q+s) (f+u) (g+v) := by
  refine ⟨D.add_mem h.f_mem k.f_mem,D.add_mem h.g_mem k.g_mem,?_,?_,?_,?_⟩
  · rw [add_mul,mul_add,mul_add,h.fg,k.fg,h.cross k a.1,k.cross h a.2,add_zero,zero_add]
  · rw [add_mul,mul_add,mul_add,h.gf,k.gf,h.symm.cross k.symm b.1,k.symm.cross h.symm b.2,
      add_zero,zero_add]
  · have m : f*r = 0 := by rw [← h.fp,mul_assoc,a.1,mul_zero]
    have n : u*p = 0 := by rw [← k.fp,mul_assoc,a.2,mul_zero]
    rw [add_mul,mul_add,mul_add,h.fp,k.fp,m,n,add_zero,zero_add]
  have m : g*s = 0 := by rw [← h.gq,mul_assoc,b.1,mul_zero]
  have n : v*q = 0 := by rw [← k.gq,mul_assoc,b.2,mul_zero]
  rw [add_mul,mul_add,mul_add,h.gq,k.gq,m,n,add_zero,zero_add]

end Pair

namespace Link

theorem refl (h : p ∈ D) (e : p*p = p) : Link D p p := ⟨p,p,h,h,e,e,e,e⟩

theorem symm (h : Link D p q) : Link D q p := by
  obtain ⟨f,g,h⟩ := h
  exact ⟨g,f,h.symm⟩

theorem trans (h : Link D p q) (k : Link D q r) : Link D p r := by
  obtain ⟨_,_,a⟩ := h
  obtain ⟨_,_,b⟩ := k
  exact ⟨_,_,a.trans b⟩

theorem sum (h : Link D p q) (k : Link D r s) (a : Separate p r) (b : Separate q s) :
    Link D (p+r) (q+s) := by
  obtain ⟨_,_,x⟩ := h
  obtain ⟨_,_,y⟩ := k
  exact ⟨_,_,x.sum y a b⟩

#print axioms Pair.qf
#print axioms Pair.trans
#print axioms Pair.cross
#print axioms Pair.sum
#print axioms refl
#print axioms symm
#print axioms trans
#print axioms sum

end Link
end Graviterra.ProbabilityMask
