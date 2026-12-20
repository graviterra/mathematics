import TetraStereo.Combinatorics.TwoMedians
import Mathlib.GroupTheory.Perm.Sign

/-!
From the two median experiments to all permutation symmetries of both
signed totals.  The active coordinates have arbitrary finite type ι.
The extra coordinate none is borrowed and must be returned unchanged.
-/
namespace Graviterra.CubeSymmetry

open Equiv Equiv.Perm BorrowedBit TwoMedians

variable {ι F : Type*} [DecidableEq ι] {r : Readings}

/-- The permutation on the active cube, extended trivially on the borrowed bit. -/
def pad (p : Perm (Bits ι)) (x : Bits (Option ι)) : Bits (Option ι)
  | none => x none
  | some i => p (x ∘ some) i

omit [DecidableEq ι] in
lemma pad_mul (p q : Perm (Bits ι)) : pad (p * q) = pad p ∘ pad q := by
  funext x j
  cases j <;> rfl

omit [DecidableEq ι] in
@[simp] lemma pad_one : pad (1 : Perm (Bits ι)) = id := by
  funext x j
  cases j <;> rfl

omit [DecidableEq ι] in
lemma pad_bij (p : Perm (Bits ι)) : Function.Bijective (pad p) := by
  have left : Function.LeftInverse (pad p⁻¹) (pad p) :=
    Function.leftInverse_iff_comp.mpr (by rw [← pad_mul, inv_mul_cancel, pad_one])
  have right : Function.RightInverse (pad p⁻¹) (pad p) :=
    Function.leftInverse_iff_comp.mpr (by rw [← pad_mul, mul_inv_cancel, pad_one])
  exact ⟨left.injective, right.surjective⟩

def ctrl (u : List ι) (t : ι) (ht : t ∉ u) : Perm (Bits ι) :=
  (TwoMedians.involution u ht).toPerm

def flip (t : ι) : Perm (Bits ι) := ctrl [] t (by simp)

lemma pad_ctrl (u : List ι) (t : ι) (ht : t ∉ u) :
    pad (ctrl u t ht) = gate (u.map some) (some t) := by
  funext x j
  cases j with
  | none => simp [pad, gate]
  | some i =>
    change gate u t (x ∘ some) i = gate (u.map some) (some t) x (some i)
    simp [gate, fire, List.all_map, Function.comp_def]

lemma flip_comm (i t : ι) (x : Bits ι) :
    flip i (flip t x) = flip t (flip i x) := by
  change gate [] i (gate [] t x) = gate [] t (gate [] i x)
  by_cases h : i = t
  · rw [h]
  funext j
  by_cases hi : j = i
  · subst j
    simp [h]
  by_cases ht : j = t
  · subst j
    simp [Ne.symm h]
  simp [hi, ht]

variable (C : Chart (Option ι) F r)

def Fixes (s : Bool) (p : Perm (Bits ι)) : Prop :=
  C.move (pad p) (C.active none s) = C.active none s

variable {C} {s : Bool}

lemma Fixes.mul {p q : Perm (Bits ι)} (hp : Fixes C s p) (hq : Fixes C s q) :
    Fixes C s (p * q) := by
  unfold Fixes at *
  rw [pad_mul, C.comp _ _ (pad_bij p) (pad_bij q), hq, hp]

variable (C) (half : ∀ s, r.overlap s = 1/2) (s : Bool)
include half

lemma fixes_ctrl (u : List ι) (t : ι) (ht : t ∉ u) (nd : u.Nodup) :
    Fixes C s (ctrl u t ht) := by
  unfold Fixes
  rw [pad_ctrl]
  exact TwoMedians.edge C half _ (nd.map (Option.some_injective ι))
    (by simpa) (by simp) (by simp) s

lemma fixes_flip (i : ι) : Fixes C s (flip i) :=
  fixes_ctrl C half s [] i (by simp) (by simp)

/-- The identity action on active totals follows from two applications
of a flip. No identity axiom occurs in the input chart. -/
lemma fixes_one (i : ι) : Fixes C s 1 := by
  have h := fixes_flip C half s i
  have he : flip i * flip i = 1 := by
    ext x : 1
    exact (TwoMedians.involution [] (t := i) (by simp)) x
  simpa only [he] using h.mul h

variable [Fintype ι]
omit half in
/-- Coordinate flips reach every vertex from any starting point. -/
lemma propagate (P : Bits ι → Prop) (start : Bits ι) (base : P start)
    (step : ∀ x t, P x → P (flip t x)) (y : Bits ι) : P y := by
  suffices h : ∀ (S : Finset ι) (z : Bits ι), (∀ i ∉ S, z i = start i) → P z from
    h Finset.univ y (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hz
    rw [show z = start by funext i; exact hz i (by simp)]
    exact base
  | @insert t S ht ih =>
    intro z hz
    by_cases h : z t = start t
    · apply ih z
      intro i hi
      by_cases he : i = t
      · exact he.symm ▸ h
      exact hz i (by simp [he, hi])
    have prev : P (flip t z) := by
      apply ih
      intro i hi
      change gate [] t z i = start i
      by_cases he : i = t
      · subst i
        rw [atTarget, nil]
        cases hz' : z t <;> cases hs : start t <;> simp_all
      rw [off he]
      exact hz i (by simp [hi, he])
    have ret : flip t (flip t z) = z :=
      (TwoMedians.involution [] (t := t) (by simp)) z
    simpa only [ret] using step _ t prev

omit half in
lemma topEdge (t : ι) (u : List ι) (hu : ∀ i, i ∈ u ↔ i ≠ t) :
    ctrl u t (by simp [hu]) =
      swap (fun _ => true) (flip t (fun _ => true)) := by
  let a : Bits ι := fun _ => true
  let b : Bits ι := flip t a
  change ctrl u t _ = swap a b
  have ha : gate u t a = b := by
    funext i
    change gate u t a i = gate [] t a i
    simp [gate, fire, a]
  have hb : gate u t b = a :=
    ha ▸ (TwoMedians.involution u (t := t) (by simp [hu])) a
  ext x : 1
  change gate u t x = swap a b x
  by_cases hxa : x = a
  · rw [hxa, ha, swap_apply_left]
  by_cases hxb : x = b
  · rw [hxb, hb, swap_apply_right]
  rw [swap_apply_of_ne_of_ne hxa hxb]
  have no : fire u x = false := by
    by_contra! h
    have hall : ∀ i ∈ u, x i = true := List.all_eq_true.mp (by simpa [fire] using h)
    by_cases hx : x t = true
    · apply hxa
      funext i
      by_cases e : i = t
      · subst i; exact hx
      exact hall i ((hu i).mpr e)
    apply hxb
    funext i
    change x i = gate [] t a i
    by_cases e : i = t
    · subst i; simp [a, hx]
    rw [off e]
    exact hall i ((hu i).mpr e)
  funext i
  by_cases e : i = t
  · subst i; simp [no]
  exact off e _ _

lemma fixes_adjacent (x : Bits ι) (t : ι) : Fixes C s (swap x (flip t x)) := by
  refine propagate (fun y => Fixes C s (swap y (flip t y))) (fun _ => true) ?_ ?_ x
  · let S := Finset.univ.erase t
    have hu : ∀ i, i ∈ S.toList ↔ i ≠ t := by simp [S]
    dsimp only
    rw [← topEdge t S.toList hu]
    exact fixes_ctrl C half s _ _ _ S.nodup_toList
  · intro y i h
    have hi := fixes_flip C half s i
    rw [← flip_comm i t y, swap_apply_apply]
    exact (hi.mul h).mul (show Fixes C s (flip i)⁻¹ from hi)

lemma fixes_swap [Nonempty ι] (x y : Bits ι) : Fixes C s (swap x y) := by
  refine propagate (fun z => Fixes C s (swap x z)) x ?_ ?_ y
  · dsimp only
    rw [swap_self]
    exact fixes_one C half s (Classical.arbitrary ι)
  · intro z t hz
    obtain rfl | hx := eq_or_ne x z
    · exact fixes_adjacent C half s x t
    obtain h' | hy := eq_or_ne x (flip t z)
    · rw [← h', swap_self]
      exact fixes_one C half s t
    have hedge := fixes_adjacent C half s z t
    rw [swap_comm, ← swap_mul_swap_mul_swap hx hy]
    exact (hedge.mul hz).mul hedge

/-- Every permutation preserves both signed totals on a nonempty cube,
using exactly the chart laws of TwoMedians with one spectator. -/
theorem bothTotals [Nonempty ι] (p : Perm (Bits ι)) :
    C.move (pad p) (C.active none s) = C.active none s := by
  change Fixes C s p
  induction p using Perm.swap_induction_on with
  | one => exact fixes_one C half s (Classical.arbitrary ι)
  | swap_mul p x y _ ih => exact (fixes_swap C half s x y).mul ih

/-- Including the zero-dimensional cube, whose only permutation is the
identity. The isolated identity-action hypothesis is used only there. -/
theorem allDimensions (identity : C.move id (C.active none s) = C.active none s)
    (p : Perm (Bits ι)) : C.move (pad p) (C.active none s) = C.active none s := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have hp : p = 1 := by ext x i; exact isEmptyElim i
    rwa [hp, pad_one]
  | inr h => exact bothTotals C half s p

#print axioms bothTotals
#print axioms allDimensions

end Graviterra.CubeSymmetry
