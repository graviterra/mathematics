import TetraStereo.Combinatorics.CubeSymmetry
import Mathlib.Data.Finset.Sort

/-!
Intrinsic signed readings on a finite binary cube. A chart reads coefficient
vectors, with sum and nonnegative scaling in the chart. No distributivity
or associativity on unrelated flags is required. The proof derives invariance
under every permutation preserving the successive visible partitions.
-/
namespace Graviterra.CubePaths
open Equiv BorrowedBit TwoMedians CubeSymmetry
noncomputable section
variable {ι F : Type*} [DecidableEq ι] {r : Readings}

def view (S : Finset ι) (x : Bits ι) : Bits ↥S := fun i => x i.val

def writeBits (S : Finset ι) (x : Bits ι) (z : Bits ↥S) : Bits ι :=
  fun i => if hi : i ∈ S then z ⟨i,hi⟩ else x i

@[simp] lemma view_write (S : Finset ι) (x : Bits ι) (z : Bits ↥S) :
    view S (writeBits S x z) = z := by
  funext i
  simp [view, writeBits]

@[simp] lemma write_twice (S : Finset ι) (x : Bits ι) (z : Bits ↥S) :
    writeBits S (writeBits S x z) (view S x) = x := by
  funext i
  by_cases h : i ∈ S <;> simp [writeBits, view, h]

/-- Apply a permutation within S, leaving all the other bits intact. -/
def localPerm (S : Finset ι) (q : Perm (Bits ↥S)) : Perm (Bits ι) where
  toFun x := writeBits S x (q (view S x))
  invFun x := writeBits S x (q.symm (view S x))
  left_inv x := by simp
  right_inv x := by simp

def Respects (p : Perm (Bits ι)) (S : Finset ι) : Prop :=
  ∀ x y, view S (p x) = view S (p y) ↔ view S x = view S y

omit [DecidableEq ι] in
lemma Respects.descend {p : Perm (Bits ι)} {S : Finset ι} (h : Respects p S)
    (j : Bits ↥S → Bits ι) (hj : ∀ z, view S (j z) = z) (x : Bits ι) :
    view S (p (j (view S x))) = view S (p x) := (h _ _).mpr (hj _)

omit [DecidableEq ι] in
lemma Respects.inv {p : Perm (Bits ι)} {S : Finset ι} (h : Respects p S) :
    Respects p.symm S := by
  intro x y
  simpa using (h (p.symm x) (p.symm y)).symm

/-- A permutation preserving the partition factors into a relabeling
of the observed values and a permutation inside each fiber. -/
lemma factor {p : Perm (Bits ι)} {S : Finset ι} (h : Respects p S) :
    ∃ (q : Perm (Bits ↥S)) (g : Perm (Bits ι)),
      p = localPerm S q * g ∧ ∀ x, view S (g x) = view S x := by
  let j := writeBits S (fun _ => false)
  have hj : ∀ z, view S (j z) = z := view_write _ _
  let q : Perm (Bits ↥S) := {
    toFun z := view S (p (j z))
    invFun z := view S (p.symm (j z))
    left_inv z := by dsimp only; rw [h.inv.descend j hj, p.symm_apply_apply, hj]
    right_inv z := by dsimp only; rw [h.descend j hj, p.apply_symm_apply, hj] }
  refine ⟨q, (localPerm S q)⁻¹ * p, by simp, fun x => ?_⟩
  change view S (writeBits S (p x) (view S (p.symm (j (view S (p x)))))) = view S x
  rw [view_write, h.inv.descend j hj, p.symm_apply_apply]

def indicator (S : Finset ι) : ι → ℝ := fun i => if i ∈ S then 1 else 0

def signed (S : Finset ι) (b : Bool) : ι → ℝ := if b then indicator S else -indicator S

/-- Compatibility data on one product chart and its subblocks. In
particular, transport concerns permutations of S, while 'bit' concerns
permutations fixing a single bit, including arbitrarily controlled ones. -/
structure Product (ι F : Type*) [DecidableEq ι] (r : Readings) where
  read : (ι → ℝ) → F
  move : Perm (Bits ι) → F → F
  sum : F → F → F
  scale : ℝ → F → F
  comp : ∀ p q v, move (p * q) v = move p (move q v)
  zero : ∀ p, move p (read 0) = read 0
  add : ∀ x y, read (x + y) = sum (read x) (read y)
  smul : ∀ (a : ℝ), 0 ≤ a → ∀ x, read (a • x) = scale a (read x)
  move_add : ∀ p v w, move p (sum v w) = sum (move p v) (move p w)
  move_smul : ∀ p (a : ℝ), 0 ≤ a → ∀ v, move p (scale a v) = scale a (move p v)
  bit : ∀ p i, (∀ x, p x i = x i) →
    move p (read (indicator {i})) = read (indicator {i})
  block : ∀ S : Finset ι, Chart (Option ↥S) F r
  active : ∀ S b, (block S).active none b = read (signed S b)
  transport : ∀ (S : Finset ι) (q : Perm (Bits ↥S)) b, move (localPerm S q) ((block S).active none b) =
    (block S).move (pad q) ((block S).active none b)

variable (C : Product ι F r) {p : Perm (Bits ι)} {x y : ι → ℝ}
def Invariant (p : Perm (Bits ι)) (x : ι → ℝ) : Prop := C.move p (C.read x) = C.read x
variable {C}

lemma Invariant.add (hx : Invariant C p x) (hy : Invariant C p y) :
    Invariant C p (x + y) := by
  unfold Invariant at *
  rw [C.add, C.move_add, hx, hy]

lemma Invariant.smul (hx : Invariant C p x) {a : ℝ} (ha : 0 ≤ a) :
    Invariant C p (a • x) := by
  unfold Invariant at *
  rw [C.smul a ha, C.move_smul p a ha, hx]

variable (C)

lemma inside (S : Finset ι) (h : ∀ i ∈ S, ∀ x, p x i = x i) :
    Invariant C p (indicator S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show indicator (∅ : Finset ι) = 0 by ext i; simp [indicator]]
    exact C.zero p
  | @insert i S hi ih =>
    have e : indicator (insert i S) = indicator {i} + indicator S := by
      funext j
      by_cases hji : j = i
      · subst j; simp [indicator, hi]
      simp [indicator, hji]
    rw [e]
    have one : Invariant C p (indicator {i}) := C.bit p i (h i (by simp))
    exact one.add (ih (fun j hj => h j (by simp [hj])))

variable (half : ∀ s, r.overlap s = 1/2)
include half

lemma local_total (S : Finset ι) (q : Perm (Bits ↥S)) (b : Bool) :
    Invariant C (localPerm S q) (signed S b) := by
  by_cases h : S.Nonempty
  · letI : Nonempty ↥S := h.to_subtype
    unfold Invariant
    rw [← C.active, C.transport, bothTotals _ half]
  obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
  rw [show signed (∅ : Finset ι) b = 0 by ext i; cases b <;> simp [signed, indicator]]
  exact C.zero _

lemma level {S : Finset ι} (h : Respects p S) : Invariant C p (indicator S) := by
  obtain ⟨q,g,rfl,hg⟩ := factor h
  have ig := inside C S (p := g) (fun i hi x => congrFun (hg x) ⟨i,hi⟩)
  have iq : Invariant C (localPerm S q) (indicator S) := local_total C half S q true
  unfold Invariant at *
  rw [C.comp, ig, iq]

variable [Fintype ι]

lemma constants (a : ℝ) : Invariant C p (fun _ => a) := by
  have h : Respects p Finset.univ := by
    have v : Function.Injective (view (Finset.univ : Finset ι)) := by
      intro x y hxy
      funext i
      exact congrFun hxy ⟨i,Finset.mem_univ _⟩
    intro x y
    rw [v.eq_iff, v.eq_iff, p.injective.eq_iff]
  obtain ⟨q,g,hp,hg⟩ := factor h
  have gr : g = 1 := by
    ext x i
    exact congrFun (hg x) ⟨i,Finset.mem_univ _⟩
  rw [gr, mul_one] at hp
  rw [hp]
  rcases le_total 0 a with ha|ha
  · rw [show (fun _ : ι => a) = a • signed Finset.univ true by
      ext i
      simp [signed, indicator]]
    exact (local_total C half _ _ _).smul ha
  rw [show (fun _ : ι => a) = (-a) • signed Finset.univ false by
    ext i
    simp [signed, indicator]]
  exact (local_total C half _ _ _).smul (neg_nonneg.mpr ha)

def visible (t : ι → ℝ) (a : ℝ) : Finset ι := Finset.univ.filter fun i => a ≤ t i
def tail (t : ι → ℝ) (a : ℝ) : ι → ℝ := fun i => max (t i - a) 0

/-- Peel consecutive layers of a signed path from its lowest level up.
Repeated losses and zero gaps are allowed. -/
lemma layers (t : ι → ℝ) (respect : ∀ a, Respects p (visible t a)) (l : List ℝ)
    (sorted : l.Pairwise (· ≤ ·)) (a : ℝ) (lo : ∀ b ∈ l, a ≤ b)
    (cover : ∀ i, a < t i → t i ∈ l) : Invariant C p (tail t a) := by
  induction l generalizing a with
  | nil =>
    have h : tail t a = 0 := by
      funext i
      have hi : t i ≤ a := le_of_not_gt fun e => List.not_mem_nil (cover i e)
      exact max_eq_right (sub_nonpos.mpr hi)
    rw [h]
    exact C.zero _
  | cons b l ih =>
    obtain ⟨blo,sort⟩ := List.pairwise_cons.mp sorted
    have ab := lo b (List.mem_cons_self ..)
    have rest := ih sort b blo (fun i hi =>
      (List.mem_cons.mp (cover i (ab.trans_lt hi))).resolve_left (ne_of_gt hi))
    have eq : tail t a = (b - a) • indicator (visible t b) + tail t b := by
      funext i
      by_cases hi : b ≤ t i
      · simp [tail, visible, indicator, hi,
          max_eq_left (sub_nonneg.mpr (ab.trans hi))]
      have ti : t i ≤ a := by
        by_contra! contra
        obtain he | hm := List.mem_cons.mp (cover i contra)
        · exact hi he.ge
        exact hi (blo _ hm)
      simp [tail, visible, indicator, hi, max_eq_right (sub_nonpos.mpr ti),
        max_eq_right (sub_nonpos.mpr (ti.trans ab))]
    rw [eq]
    exact ((level C half (respect b)).smul (sub_nonneg.mpr ab)).add rest

/-- Any relabeling preserving the visible partitions of a signed path
preserves its reading. The weights need not be ordered or distinct. -/
theorem signedPaths (t : ι → ℝ) (respect : ∀ a, Respects p (visible t a)) :
    C.move p (C.read t) = C.read t := by
  let S := Finset.univ.image t
  obtain ⟨a,ha⟩ := S.bddBelow
  have ha' : ∀ i, a ≤ t i := fun i => ha (Finset.mem_image_of_mem t (Finset.mem_univ i))
  have l := layers C half t respect (S.sort (· ≤ ·)) (S.pairwise_sort _)
    a (fun b hb => ha (by simpa using hb))
    (fun i _ => by simp [S])
  have h : (fun _ : ι => a) + tail t a = t := by
    ext i
    simp [tail, max_eq_left (sub_nonneg.mpr (ha' i))]
  exact h ▸ (constants C half (p := p) a).add l

/-- Two labelings with the same visible equivalence relations give the
same reading, without identifying the names of their prefix values. -/
theorem intrinsic (t : ι → ℝ) (f g : Perm (Bits ι))
    (same : ∀ a x y, view (visible t a) (f.symm x) = view (visible t a) (f.symm y) ↔
                      view (visible t a) (g.symm x) = view (visible t a) (g.symm y)) :
    C.move f (C.read t) = C.move g (C.read t) := by
  have h : ∀ a, Respects (f⁻¹ * g) (visible t a) := by
    intro a x y
    simpa only [g.symm_apply_apply] using
      same a (g x) (g y)
  calc
    C.move f (C.read t) = C.move f (C.move (f⁻¹ * g) (C.read t)) :=
      congrArg (C.move f) (signedPaths C half t h).symm
    _ = C.move g (C.read t) := by rw [← C.comp, mul_inv_cancel_left]

#print axioms factor
#print axioms level
#print axioms signedPaths
#print axioms intrinsic

end
end Graviterra.CubePaths
