import TetraStereo.Combinatorics.LeapGapHeight

/-! # Testing real intersections of two independent row planes

The common denominator is the squared length of the cross product.
The branch bit chooses one of the two possible signs of the final
radical. The two choices agree at a tangency.
-/
namespace TetraStereo.Combinatorics.Gap
noncomputable section

structure Pair where
  f : Plane
  j : Plane

namespace Pair
variable (p : Pair)

def w := p.f.n.cross p.j.n
def D := p.w.dot p.w
def E (t : ℝ) := (p.D:ℝ) - (p.j.n.dot p.j.n:ℝ) * p.f.offset t -
    (p.f.n.dot p.f.n:ℝ) * p.j.offset t
def F : ℤ := 2 * side p.f.positive * side p.j.positive * p.f.n.dot p.j.n

def test (branch : Bool) (r : Plane) : Test where
  A := p.f.offset
  B := p.j.offset
  T := r.offset
  E := p.E
  F _ := p.F
  a _ := ((side p.f.positive * r.n.dot (p.j.n.cross p.w) : ℤ):ℝ)
  b _ := ((side p.j.positive * r.n.dot (p.w.cross p.f.n) : ℤ):ℝ)
  c _ := ((side branch * r.n.dot p.w : ℤ):ℝ)
  d _ := ((-side r.positive * p.D : ℤ):ℝ)

def nested (t : ℝ) :=
  p.E t + (p.F:ℝ) * √(p.f.offset t * p.j.offset t)

structure Bounded (H : ℝ) : Prop where
  f : p.f.Bounded H
  j : p.j.Bounded H

namespace Bounded
variable {p : Pair} {H r t : ℝ} (h : p.Bounded H)

private theorem signed {u : ℤ} (s : Bool) (b : |(u:ℝ)| ≤ scale H) :
    Mass (fun _ => ((side s*u:ℤ):ℝ)) (scale H) :=
  (Mass.const _).mono (by rw [Int.cast_mul,abs_mul,side_abs,one_mul]; exact b)

private theorem factor {a : ℝ} (hh : 1 ≤ H) (b : a ≤ 12*H^4) :
    a ≤ scale H :=
  b.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

include h

theorem w : p.w.Cap (2*(H*H)) := h.f.cap.cross h.j.cap

theorem D : |(p.D:ℝ)| ≤ 12*H^4 := by
  have e := h.w.dot h.w
  convert e using 1
  ring

theorem E (hh : 1 ≤ H) : Mass p.E (scale H) := by
  have j := (Mass.const _).mono (h.j.cap.dot h.j.cap)
  have f := (Mass.const _).mono (h.f.cap.dot h.f.cap)
  have m := (((Mass.const _).mono h.D).sub (j.mul h.f.offset)).sub (f.mul h.j.offset)
  apply m.mono
  unfold scale
  linarith only [pow_le_pow_right₀ hh (show 3 ≤ (4:ℕ) by decide),
    show 0 ≤ H^4 by positivity]

theorem F (hh : 1 ≤ H) : |(p.F:ℝ)| ≤ scale H := by
  rw [Pair.F,Int.cast_mul,Int.cast_mul,Int.cast_mul,abs_mul,abs_mul,abs_mul,
    side_abs,side_abs,mul_one,mul_one,Int.cast_ofNat,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  unfold scale
  linarith only [h.f.cap.dot h.j.cap,pow_le_pow_right₀ hh (show 2 ≤ (4:ℕ) by decide),
    show 0 ≤ H^4 by positivity]

theorem test (hh : 1 ≤ H) (branch : Bool) {a : Plane} (ha : a.Bounded H) :
    (p.test branch a).Small (scale H) := by
  have le := le_scale hh
  refine ⟨scale_ge hh,h.f.offset.mono le,h.j.offset.mono le,ha.offset.mono le,
    h.E hh,(Mass.const _).mono (h.F hh),?_,?_,?_,?_⟩
  · apply signed
    apply factor hh
    exact (ha.cap.dot (h.j.cap.cross h.w)).trans (le_of_eq (by ring))
  · apply signed
    apply factor hh
    exact (ha.cap.dot (h.w.cross h.f.cap)).trans (le_of_eq (by ring))
  · apply signed
    apply factor hh
    refine (ha.cap.dot h.w).trans ?_
    linarith only [pow_le_pow_right₀ hh (show 3 ≤ (4:ℕ) by decide),
      show 0 ≤ H^4 by positivity]
  · change Mass (fun _ => ((-side a.positive * p.D : ℤ):ℝ)) (scale H)
    apply (Mass.const _).mono
    rw [Int.cast_mul,abs_mul,Int.cast_neg,abs_neg,side_abs,one_mul]
    exact factor hh h.D

theorem nested (i : Inside (scale H) r t) (hh : 1 ≤ H) :
    Same (p.nested r) (p.nested t) := by
  have hs := h.test hh true h.f
  exact hs.rad_same i
    ⟨p.f.offset_nonneg i.rpos.le,p.j.offset_nonneg i.rpos.le,p.f.offset_nonneg i.rpos.le⟩
    ⟨p.f.offset_nonneg i.tpos.le,p.j.offset_nonneg i.tpos.le,p.f.offset_nonneg i.tpos.le⟩

theorem row (i : Inside (scale H) r t) (hh : 1 ≤ H)
    (branch : Bool) {a : Plane} (ha : a.Bounded H) (hit : 0 ≤ p.nested r) :
    Same ((p.test branch a).result r) ((p.test branch a).result t) :=
  (h.test hh branch ha).result_same i
    ⟨⟨p.f.offset_nonneg i.rpos.le,p.j.offset_nonneg i.rpos.le,
      a.offset_nonneg i.rpos.le⟩,hit⟩

end Bounded
end Pair

namespace Plane
def pole (a : Plane) (s : Bool) (t : ℝ) :=
  ((side s * a.n.z : ℤ):ℝ) + ((-side a.positive:ℤ):ℝ)*√(a.offset t)

theorem Bounded.pole {H r t : ℝ} {a : Plane} (ha : a.Bounded H) (hh : 1 ≤ H)
    (i : Inside (scale H) r t) (s : Bool) : Same (a.pole s r) (a.pole s t) := by
  have hz := ha.cap.2.2.trans (le_scale hh)
  refine i.pole ((Mass.const (side s * a.n.z)).mono ?_)
    ((Mass.const (-side a.positive)).mono ?_) (ha.offset.mono (le_scale hh))
    (a.offset_nonneg i.rpos.le) (a.offset_nonneg i.tpos.le)
  · rwa [Int.cast_mul,abs_mul,side_abs,one_mul]
  · rw [Int.cast_neg,abs_neg,side_abs]
    exact scale_ge hh
end Plane

assert_kernel_only Pair.Bounded.test
assert_kernel_only Pair.Bounded.nested
assert_kernel_only Pair.Bounded.row
assert_kernel_only Plane.Bounded.pole
end
end TetraStereo.Combinatorics.Gap
