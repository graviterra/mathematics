import TetraStereo.Combinatorics.GeoFlagDefs
import TetraStereo.Combinatorics.GeoPlaneBase

/-!
# A common height on adjacent edges

When two modular heights agree on a corner whose affine span contains the
height directions, their difference comes from the base. On either incident
edge the difference is a multiple of the edge coordinate. Subtracting its
value at the other endpoint, with the corresponding linear weights, removes
the ambiguity without dividing in the prime field.
-/
namespace Zakharov.Family.Common
open Finset Filter Specialize Specialize.Triple
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 2}
  {A J : Support (Fin n)} {z T U : Row (Fin n)}

def FieldRow {K : Type} [CommRing K] {d : ℕ}
    (X : Fin n → Fin d → K) (W : Fin n → K) :=
  ∃ (c : K) (a : Fin d → K), ∀ i, W i = c + ∑ l, a l * X i l

theorem FieldRow.linear {K : Type} [CommRing K] {d : ℕ} {X : Fin n → Fin d → K}
    {R S : Fin n → K} (hr : FieldRow X R) (hs : FieldRow X S) (a b : K) :
    FieldRow X (fun i => a * R i + b * S i) := by
  obtain ⟨c,v,hv⟩ := hr
  obtain ⟨d,w,hw⟩ := hs
  refine ⟨a*c+b*d,fun j => a*v j+b*w j,?_⟩
  intro i
  simp only [hv,hw,mul_add,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  ring

/-- Fixed integral representatives on the corner, up to a common denominator. -/
theorem corner_row (B : Base f 2) (sub : ∀ i, J i → A i)
    (ht : f.data A T) (hu : f.data A U)
    (h : ∀ᶠ j in (u : Filter ℕ), ∃ W : Fin n → ZMod (f.p j),
      (∀ i, J i → W i = z i) ∧
      Mix (layers B.b) A (fun i => (T i : ZMod (f.p j)))
        (fun i => (U i : ZMod (f.p j))) W) :
    ∃ (d : ℤ) (r : Row (Fin n)), d ≠ 0 ∧ f.data A r ∧ ∀ i, J i → d*z i = r i := by
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => hj.trans_le (f.grows j)
  have sp : Span (extra (extra (layers B.b) T) U) J z := by
    apply (span_iff _ _ _ u f.p f.prime big).mpr
    refine h.mono ?_
    rintro j ⟨W,hw,a,b,c,hc⟩
    refine ⟨fun k => k.elim b (fun t => t.elim a c),fun i hi => ?_⟩
    rw [← hw i hi,hc i (sub i hi)]
    simp only [Fintype.sum_option,extra,Option.elim]
    ac_rfl
  obtain ⟨d,hd,a,ha⟩ := sp
  let r := fun i => a none * U i + a (some none) * T i +
    (a (some (some none)) + ∑ l, a (some (some (some l))) * B.b l i)
  have hr : f.data A r := by
    have aff := B.affine (fun l => a (some (some (some l)))) (a (some (some none)))
    simpa only [one_mul] using Family.linear
      (Family.linear hu ht (a none) (a (some none))) (restrict aff (fun _ _ => trivial)) 1 1
  refine ⟨d,r,hd,hr,?_⟩
  intro i hi
  rw [ha i hi]
  simp only [r,Fintype.sum_option,layers,extra,mul_one]
  ac_rfl

/-- A vanishing base-affine difference on the bottom corner is proportional
to the vertical coordinate along the entire incident side. -/
private theorem proportional {K : Type} [CommRing K] {x y : Fin n → K}
    {V : Fin n → K} {o t : Fin n} (ho : V o = 0) (yo : y o = 0)
    (yt : y t = 2) (ht : A t) (m : K)
    (line : ∀ i, A i → x i = x o + m * y i) (c a b : K)
    (eq : ∀ i, V i = c + (a*x i + b*y i)) :
    ∀ i, A i → 2 * V i = y i * V t := by
  have hc : c + a*x o = 0 := by simpa [eq o,yo] using ho
  intro i hi
  rw [eq i,eq t,line i hi,line t ht,yt]
  linear_combination (2-y i)*hc

theorem centered (B : Base f 2) {o t : Fin n}
    (ho : J o) (yo : B.b 1 o = 0) (yt : B.b 1 t = 2) (ht : A t)
    (m : ℤ) (line : ∀ i, A i → B.b 0 i = B.b 0 o + m*B.b 1 i)
    (rigid : ∀ᶠ j in (u : Filter ℕ), ∀ W : Fin n → ZMod (f.p j),
      FieldRow (f.X j) W → (∀ i, J i → W i = 0) →
        FieldRow (fun i l => (B.b l i : ZMod (f.p j))) W)
    (sub : ∀ i, J i → A i)
    {r : Row (Fin n)} {d : ℤ} (hr : f.data A r) (corner : ∀ i, J i → d*z i = r i) :
    ∀ᶠ j in (u : Filter ℕ), ∀ W : Fin n → ZMod (f.p j),
      FieldRow (f.X j) W → (∀ i, J i → W i = z i) →
        ∀ i, A i → (d:ZMod (f.p j)) * (2*W i - B.b 1 i * W t) =
          ((2*r i-B.b 1 i*r t : ℤ) : ZMod (f.p j)) := by
  refine (rigid.and ((f.affine _ _).mp hr)).mono ?_
  rintro j ⟨hj,c,a,ha⟩ W hW hJ
  let R (i) := c + ∑ l, a l * f.X j i l
  have hR : FieldRow (f.X j) R := ⟨c,a,fun _ => rfl⟩
  let V := fun i => (d : ZMod (f.p j)) * W i + (-1) * R i
  have zero (i) (hi : J i) : V i = 0 := by
    have hh : R i = (r i : ZMod (f.p j)) := (ha i (sub i hi)).symm
    simp only [V,hJ i hi,hh,← corner i hi,Int.cast_mul]
    ring
  obtain ⟨q,b,hb⟩ := hj V (hW.linear hR d (-1)) zero
  simp only [Fin.sum_univ_two] at hb
  have diff := proportional (x:=fun i => (B.b 0 i : ZMod (f.p j)))
    (y:=fun i => (B.b 1 i : ZMod (f.p j))) (zero o ho)
    (by simp [yo]) (by simp [yt]) ht m (fun i hi => by simp [line i hi]) q (b 0) (b 1) hb
  intro i hi
  have eq := diff i hi
  have ri : R i = (r i : ZMod (f.p j)) := (ha i hi).symm
  have rt : R t = (r t : ZMod (f.p j)) := (ha t ht).symm
  simp only [V,ri,rt] at eq
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linear_combination eq

assert_kernel_only corner_row
assert_kernel_only centered
end Zakharov.Family.Common
