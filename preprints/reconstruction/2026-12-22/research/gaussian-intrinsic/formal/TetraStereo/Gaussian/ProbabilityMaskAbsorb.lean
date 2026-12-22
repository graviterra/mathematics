import TetraStereo.Gaussian.ProbabilityMaskLink

/-!
# Graviterra — absorbing an equivalent orthogonal part

The two inclusions and projections of a self-doubling commute with the
chosen idempotent. One copy fills its former support and the other
fills an equivalent disjoint support.
-/

namespace Graviterra.ProbabilityMask
variable {R : Type} [Ring R] {D : Subring R} {p q r s f g u v : R}

def Doubles (D : Subring R) (p : R) :=
  ∃ r s, r+s = p ∧ Separate r s ∧ Link D p r ∧ Link D p s

theorem corner (hp : p ∈ D) (pp : p*p = p) (hf : f ∈ D) (hg : g ∈ D) (gf : g*f = 1) :
    Pair D p (f*p*g) (f*p) (p*g) := by
  refine ⟨D.mul_mem hf hp,D.mul_mem hp hg,?_,?_,?_,?_⟩
  · rw [← mul_assoc,mul_assoc f p p,pp]
  · rw [mul_assoc,← mul_assoc g,gf,one_mul,pp]
  · rw [mul_assoc,pp]
  rw [mul_assoc,← mul_assoc g,← mul_assoc g,gf,one_mul,← mul_assoc,pp]

theorem orthogonal (h : g*u = 0) (f v p : R) : f*p*g*(u*p*v) = 0 := by
  rw [mul_assoc,← mul_assoc g,← mul_assoc g,h,zero_mul,zero_mul,mul_zero]

theorem double (hp : p ∈ D) (pp : p*p = p)
    (hf : f ∈ D) (hg : g ∈ D) (hu : u ∈ D) (hv : v ∈ D)
    (gf : g*f = 1) (vu : v*u = 1) (gu : g*u = 0) (vf : v*f = 0) (e : f*g+u*v = 1)
    (l : f*p = p*f) (r : u*p = p*u) : Doubles D p := by
  refine ⟨f*p*g,u*p*v,?_,⟨orthogonal gu _ _ _,orthogonal vf _ _ _⟩,
    ⟨_,_,corner hp pp hf hg gf⟩,⟨_,_,corner hp pp hu hv vu⟩⟩
  rw [l,r,mul_assoc,mul_assoc,← mul_add,e,mul_one]

theorem Doubles.absorb (h : Doubles D p) (e : Link D p q) (d : Separate p q) : Link D p (p+q) := by
  obtain ⟨r,s,eq,a,x,y⟩ := h
  exact eq ▸ (x.symm.sum (y.symm.trans e) a d)

theorem Separate.left (h : Separate p r) (k : Separate q r) : Separate (p+q) r := by
  constructor
  · rw [add_mul,h.1,k.1,zero_add]
  rw [mul_add,h.2,k.2,zero_add]

theorem Separate.symm (h : Separate p q) : Separate q p := ⟨h.2,h.1⟩

theorem Doubles.enlarge (h : Doubles D p) (e : Link D p q) (d : Separate p q)
    (r₀ : Link D r r) (a : Separate p r) (b : Separate q r) :
    Link D (p+r) (p+r+q) := by
  rw [add_right_comm p r q]
  exact (h.absorb e d).sum r₀ a (a.left b)

#print axioms corner
#print axioms orthogonal
#print axioms double
#print axioms Doubles.absorb
#print axioms Separate.left
#print axioms Doubles.enlarge

end Graviterra.ProbabilityMask
