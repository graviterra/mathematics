import TetraStereo.Combinatorics.CubeChart

/-!
Turn a Euclidean block on a cone of flags into the chart used for the
two-median reduction. A negative bit is a matching, so it is preserved
by a permutation commuting with the flip of that bit. Calibration is
only on three signed coordinates. Padding, cancellation, and the
transport of the full totals are consequences.
-/
namespace Graviterra.CubeChart
open Equiv BorrowedBit TwoMedians CubeSymmetry CubePaths
noncomputable section
variable {F ι : Type*} [DecidableEq ι] [Fintype ι] {D : Cone F} {r : Readings}

structure Block (ι : Type*) [DecidableEq ι] [Fintype ι] (D : Cone F) (r : Readings)
    extends Flat ι D where
  move : (Bits ι → Bits ι) → F → F
  rigid : ∀ f, Function.Bijective f → D.Rigid (move f)
  comp : ∀ f g, Function.Bijective f → Function.Bijective g → ∀ v,
    move (f ∘ g) v = move f (move g v)
  positive : ∀ f : Bits ι → Bits ι, Function.Bijective f → ∀ i, (∀ x y, f x i = f y i ↔ x i = y i) →
    move f (read (signed {i} true)) = read (signed {i} true)
  negative : ∀ f : Bits ι → Bits ι, Function.Bijective f → ∀ i, Function.Commute f (gate [] i) →
    move f (read (signed {i} false)) = read (signed {i} false)
  triple : ∀ {a b t : ι}, a ≠ b → a ≠ t → b ≠ t → ∀ s,
    D.q (move (gate [a,b] t) (read (signed {a,b,t} s))) (read (signed {a,b,t} s)) =
      (r.distance s)^2

namespace Block
variable (B : Block ι D r)

lemma subset_fixed (f : Bits ι → Bits ι) (hf : Function.Bijective f)
    (S : Finset ι) (s : Bool)
    (h : ∀ i ∈ S, B.move f (B.read (signed {i} s)) = B.read (signed {i} s)) :
    B.move f (B.read (signed S s)) = B.read (signed S s) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show signed (∅ : Finset ι) s = 0 by ext i; cases s <;> simp [signed, indicator]]
    rw [B.zero, (B.rigid f hf).zero]
  | @insert i S hi ih =>
    have e : signed (insert i S) s = signed {i} s + signed S s := by
      funext j
      by_cases hji : j = i
      · subst j; cases s <;> simp [signed, indicator, hi]
      cases s <;> simp [signed, indicator, hji]
    rw [e, B.toFlat.add, (B.rigid f hf).sum, h _ (by simp),
      ih (fun j hj => h j (by simp [hj]))]

lemma flip_fixed (t : ι) (s : Bool) :
    B.move (gate [] t) (B.read (signed Finset.univ s)) = B.read (signed Finset.univ s) := by
  have hf := (TwoMedians.involution [] (t := t) (by simp)).bijective
  apply B.subset_fixed _ hf
  intro i _
  cases s with
  | false => exact B.negative _ hf _ (fun x => flip_comm t i x)
  | true =>
    apply B.positive _ hf
    intro x y
    by_cases hi : i = t
    · subst i; simp
    simp [off hi]

lemma spectator {i : ι} {u : List ι} {t : ι} (ht : t ∉ u) (hi : i ∉ u)
    (hit : i ≠ t) (s : Bool) :
    B.move (gate u t) (B.read (signed {i} s)) = B.read (signed {i} s) := by
  have hf := (TwoMedians.involution u ht).bijective
  cases s with
  | true => exact B.positive _ hf _ (fun x y => by simp [off hit])
  | false =>
    apply B.negative _ hf
    intro x
    funext j
    by_cases h : j = t
    · subst j; simp only [atTarget, off hit.symm, untouched hi]
    by_cases g : j = i
    · subst j; simp only [atTarget, off hit, nil]
    simp only [off h, off g]

lemma padded {a b t : ι} (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)
    (s : Bool) (hs : r.distance s = 0) :
    B.move (gate [a,b] t) (B.read (signed Finset.univ s)) = B.read (signed Finset.univ s) := by
  let T : Finset ι := {a,b,t}
  have first : B.move (gate [a,b] t) (B.read (signed T s)) = B.read (signed T s) :=
    (D.sep _ _).mp (by rw [show T = {a,b,t} by rfl, B.triple ab at' bt, hs, zero_pow (by decide)])
  have ht : t ∉ [a,b] := by simp [at'.symm, bt.symm]
  have hf := (TwoMedians.involution _ ht).bijective
  have rest : B.move (gate [a,b] t) (B.read (signed Tᶜ s)) = B.read (signed Tᶜ s) := by
    apply B.subset_fixed _ hf
    intro i hi
    simp [T] at hi
    exact B.spectator ht (by simp [hi]) hi.2.2 _
  have e : signed Finset.univ s = signed T s + signed Tᶜ s := by
    funext j
    by_cases hj : j ∈ T <;> cases s <;> simp [signed, indicator, hj]
  rw [e, B.toFlat.add, (B.rigid _ hf).sum, first, rest]

def chart : TwoMedians.Chart ι F r where
  total s := B.read (signed Finset.univ s)
  active i s := B.read (signed (Finset.univ.erase i) s)
  wire i s := B.read (signed {i} s)
  sum := D.sum
  move := B.move
  comp := B.comp
  flip := B.flip_fixed
  transport := B.padded
  cancel i s := by
    rw [← B.toFlat.add]
    congr 1
    funext j
    by_cases h : j = i <;> cases s <;> simp [signed, indicator, h]
  action u t v w ht := (B.rigid _ (TwoMedians.involution u ht).bijective).sum v w
  spectator := B.spectator
end Block

/-- The smaller padded blocks use the same readings, including when
a permutation of their active bits is extended by the identity. -/
structure Family (ι : Type*) [DecidableEq ι] [Fintype ι] (D : Cone F) (r : Readings)
    extends Block ι D r where
  sub : ∀ S : Finset ι, Block (Option ↥S) D r
  active : ∀ S b, (sub S).chart.active none b = read (signed S b)
  transport : ∀ (S : Finset ι) (p : Perm (Bits ↥S)) b,
    move (localPerm S p) ((sub S).chart.active none b) =
      (sub S).move (pad p) ((sub S).chart.active none b)

namespace Family
variable (A : Family ι D r)

/-- The Euclidean data, orbit laws and the calibrated local gate now
supply every field of the signed chart used by CubeAdaptPaths. -/
def product : CubePaths.Product ι F r where
  read := A.read
  move p := A.move p
  sum := D.sum
  scale := D.scale
  comp p q := A.comp _ _ p.bijective q.bijective
  zero p := by rw [A.zero, (A.rigid _ p.bijective).zero]
  add := A.toFlat.add
  smul := A.toFlat.smul
  move_add p := (A.rigid _ p.bijective).sum
  move_smul p := (A.rigid _ p.bijective).scale
  bit p i hi := A.positive _ p.bijective i (fun x y => by rw [hi, hi])
  block S := (A.sub S).chart
  active := A.active
  transport := A.transport

def chartAt (p : Perm (Bits ι)) : Flat ι D := A.toFlat.moved _ (A.rigid _ p.bijective)

variable (half : ∀ s, r.overlap s = 1/2)
include half

lemma constant (p : Perm (Bits ι)) (a : ℝ) :
    (A.chartAt p).read (fun _ => a) = A.read (fun _ => a) :=
  CubePaths.constants A.product half (p := p) a

/-- A common translation is an isometry on arbitrary pairs of readings.
The reverse inequality uses the negative translation in the two charts. -/
theorem shift (p q : Perm (Bits ι)) (x y : ι → ℝ) (a : ℝ) :
    D.q ((A.chartAt p).read (x + fun _ => a)) ((A.chartAt q).read (y + fun _ => a)) =
    D.q ((A.chartAt p).read x) ((A.chartAt q).read y) :=
  (A.chartAt p).translate (A.chartAt q) x y (fun _ => a)
    ((A.constant half p a).trans (A.constant half q a).symm)
    ((A.constant half p (-a)).trans (A.constant half q (-a)).symm)

end Family
#print axioms Block.chart
#print axioms Family.product
#print axioms Family.shift
end
end Graviterra.CubeChart
