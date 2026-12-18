import TetraStereo.Combinatorics.LiftZRest

/-! Three coupled directions in the nineteen-label pyramid. The ground
moment is 36 when the base is full. A large coordinate can occur twice
only at a side midpoint. Counting such double contributions is essential. -/
namespace Zakharov.Family.Pit
open Ten ModelFilter Face

structure Track where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  t : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ

namespace Track
def base (x : Track) := x.a+x.b+x.c+x.d+x.t
def mid (x : Track) := x.e+x.f+x.g
def mass (x : Track) := x.base+x.mid+x.h
def mom (x : Track) := x.b+2*x.c+3*x.d+4*x.t
def tail (x : Track) := x.c+x.d+x.t

structure Local (x : Track) : Prop where
  total : x.mass = 19
  low : x.base ≤ 9
  high : x.mid ≤ 9
  tip : x.h ≤ 2
  non : 0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d ∧ 0 ≤ x.t ∧ 0 ≤ x.g
  lines : x.a ≤ 4 ∧ x.b ≤ 4 ∧ x.c ≤ 4 ∧ x.e ≤ 4 ∧ x.f ≤ 4 ∧ x.g ≤ 2
  zero : x.a+x.e+x.h ≤ 9
  zeroMod : x.a+x.e+x.h = 9 → 3 ∣ x.e+2*x.h
  two : x.c+x.f+x.h ≤ 9
  twoMod : x.c+x.f+x.h = 9 → 3 ∣ x.f+2*x.h
  ground : x.base = 9 → 3 ∣ x.mom
  rigid : x.mid = 9 → x.e = 4 ∧ x.f = 4 ∧ x.g = 1

def Good (x : Track) :=
  x.t = 0 ∧ x.mass = 19 ∧ x.base ≤ 9 ∧ x.mid ≤ 9 ∧ x.h ≤ 2 ∧
  0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d ∧ 0 ≤ x.g ∧
  x.a ≤ 4 ∧ x.b ≤ 4 ∧ x.c ≤ 4 ∧ x.e ≤ 4 ∧ x.f ≤ 4 ∧ x.g ≤ 2 ∧
  x.a+x.e+x.h ≤ 9 ∧ (x.a+x.e+x.h = 9 → 3 ∣ x.e+2*x.h) ∧
  x.c+x.f+x.h ≤ 9 ∧ (x.c+x.f+x.h = 9 → 3 ∣ x.f+2*x.h) ∧
  (x.base = 9 → 3 ∣ x.mom) ∧ (x.mid = 9 → x.e = 4 ∧ x.f = 4 ∧ x.g = 1) ∧
  (x.h = 2 → (x.base = 9 → x.mom ≤ 18-3*x.g ∧ x.tail ≤ x.e+1) ∧
    (x.base = 8 → x.mom ≤ 16 ∧ x.tail ≤ 4))

theorem extreme {x : Track} (s : Local x) : 0 < x.tail ∧ (0 < x.d ∨ 0 < x.t ∨ 0 < x.g) := by
  rcases s with ⟨tot,lo,hi,tip,non,lines,zero,zmod,two,tmod,_,rigid⟩
  unfold mass at tot
  by_cases h : x.mid = 9
  · have := rigid h
    unfold tail base at *
    omega
  · have ht : x.h = 2 ∧ x.mid = 8 ∧ x.base = 9 := by omega
    by_cases hg : x.g = 0
    · unfold mid at ht
      have ee : x.e = 4 ∧ x.f = 4 := by omega
      have small : x.a ≤ 2 ∧ x.c ≤ 2 := by omega
      unfold tail base at *
      omega
    · unfold tail base at *
      omega

theorem lower {x : Track} (s : Local x) (tip : x.h = 2) :
    (x.base = 9 → 3*x.e ≤ x.mom ∧ x.e-1 ≤ x.tail) ∧
    (x.base = 8 → 8 ≤ x.mom ∧ 2 ≤ x.tail) := by
  rcases s with ⟨tot,lo,hi,_,non,lines,zero,zmod,_,_,ground,rigid⟩
  unfold mass at tot
  constructor
  · intro eq
    have := ground eq
    have lim : x.a+x.e ≤ 6 := by omega
    unfold base mom tail at *
    omega
  · intro eq
    have := rigid (by omega)
    unfold base mom tail at *
    omega

structure Joint (x y z : Track) : Prop where
  aligned : y.base = x.base ∧ z.base = x.base ∧ y.h = x.h ∧ z.h = x.h
  total : x.mom+y.mom+z.mom = 4*x.base
  other : x.mid+x.g ≤ y.e+z.e+2
  repeats : x.tail+y.tail+z.tail ≤ x.base+12-3*x.h-2*x.mid+x.e+y.e+z.e

theorem reduce {x y z : Track} (s : Local x) (r : Local y) (u : Local z)
    (j : Joint x y z) (last : x.t = 0) : Good x := by
  refine ⟨last,s.total,s.low,s.high,s.tip,s.non.1,s.non.2.1,s.non.2.2.1,
    s.non.2.2.2.1,s.non.2.2.2.2.2,s.lines.1,s.lines.2.1,s.lines.2.2.1,
    s.lines.2.2.2.1,s.lines.2.2.2.2.1,s.lines.2.2.2.2.2,
    s.zero,s.zeroMod,s.two,s.twoMod,s.ground,s.rigid,?_⟩
  rintro tip
  obtain ⟨al,tot,other,reps⟩ := j
  have yy := lower r (by omega)
  have zz := lower u (by omega)
  have mass := s.total
  unfold Track.mass at mass
  constructor
  · intro eq
    have y9 := yy.1 (by omega)
    have z9 := zz.1 (by omega)
    omega
  · intro eq
    have y8 := yy.2 (by omega)
    have z8 := zz.2 (by omega)
    have a := s.rigid (by omega)
    have b := r.rigid (by have p := r.total; unfold Track.mass at p; omega)
    have c := u.rigid (by have p := u.total; unfold Track.mass at p; omega)
    omega

assert_kernel_only extreme
assert_kernel_only lower
assert_kernel_only reduce
end Track
end Zakharov.Family.Pit
