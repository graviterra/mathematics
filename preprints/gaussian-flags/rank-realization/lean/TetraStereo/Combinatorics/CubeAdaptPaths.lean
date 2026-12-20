import TetraStereo.Combinatorics.CubeAdapt
import Mathlib.Data.Nat.Log

/-!
Recover the actual signed loss times from the cardinalities of the
partitions. Prove existence and uniqueness of the reading obtained from
any adapted labeling, for a fixed reference identification of outcomes.
-/
namespace Graviterra.CubeAdapt
open CubePaths TwoMedians
noncomputable section
variable {α F : Type*} {n : ℕ} {R : Setoid α} {e : α ≃ Word n}

def width (R : Setoid α) : ℕ := Nat.log 2 (Nat.card (Quotient R))

lemma numCells {j : ℕ} (hj : j ≤ n) (h : ∀ x y, R.r x y ↔ Same j (e x) (e y)) :
    Nat.card (Quotient R) = 2^j := by
  let f : α → Word j := fun x i => e x (Fin.castLE hj i)
  have onto : Function.Surjective f := by
    intro u
    let z : Word n := fun i => if hi : i.val < j then u ⟨i.val,hi⟩ else false
    refine ⟨e.symm z, ?_⟩
    funext i
    simp [f, z, i.isLt]
  have hr : R = Setoid.ker f := by
    apply Setoid.ext
    intro x y
    rw [h, Setoid.ker_def]
    constructor
    · intro he
      exact funext (fun i => he (Fin.castLE hj i) i.isLt)
    intro he i hi
    exact congrFun he ⟨i.val,hi⟩
  rw [hr]
  exact (Nat.card_congr (Setoid.quotientKerEquivOfSurjective f onto)).trans (cardWord j)

lemma Adapted.canonical (h : Adapted e R) :
    width R ≤ n ∧ Nat.card (Quotient R) = 2^(width R) ∧
    ∀ x y, R.r x y ↔ Same (width R) (e x) (e y) := by
  obtain ⟨j,hj,h⟩ := h
  have cells := numCells hj h
  rw [show width R = j by unfold width; rw [cells, Nat.log_pow (by decide)]]
  exact ⟨hj, cells, h⟩

/-- Each nontrivial equivalence holds on a left neighborhood whenever
it holds. This is the convention that the score at a loss is still kept. -/
structure Path (P : ℝ → Setoid α) : Prop where
  chain : Monotone P
  uniform : ∀ a, Uniform (P a)
  early : ∃ a, ∀ x y, (P a).r x y → x = y
  late : ∃ a, ∀ x y, (P a).r x y
  left : ∀ a x y, (P a).r x y → ∃ b < a, (P b).r x y

variable {P : ℝ → Setoid α}

def times (P : ℝ → Setoid α) (i : Fin n) : ℝ :=
  sSup {a : ℝ | i.val < width (P a)}

lemma Path.separation (h : Path P) (x y : α) (hne : x ≠ y) (a : ℝ) :
    a ≤ sSup {b : ℝ | ¬ (P b).r x y} ↔ ¬ (P a).r x y := by
  let A := {b : ℝ | ¬ (P b).r x y}
  obtain ⟨u,hu⟩ := h.early
  have ne : A.Nonempty := ⟨u, fun hh => hne (hu x y hh)⟩
  have upper (b : ℝ) (hb : (P b).r x y) : b ∈ upperBounds A := by
    intro t ht
    exact le_of_not_gt fun e => ht (h.chain e.le hb)
  constructor
  · intro ha he
    obtain ⟨b,hb,hm⟩ := h.left a x y he
    exact (not_le.mpr hb) (ha.trans (csSup_le ne (upper b hm)))
  obtain ⟨v,hv⟩ := h.late
  exact fun hm => le_csSup (show BddAbove A from ⟨v,upper v (hv x y)⟩) hm

/-- For each coordinate use the two words differing at that coordinate
alone. Their last separating time recovers the canonical threshold. -/
lemma Path.cut (h : Path P) (he : ∀ a, Adapted e (P a)) (i : Fin n) (a : ℝ) :
    a ≤ times P i ↔ i.val < width (P a) := by
  let x : Word n := fun _ => false
  let y : Word n := fun j => decide (j = i)
  have ne : e.symm x ≠ e.symm y := by
    intro eq
    have hh := congrFun (e.symm.injective eq) i
    simp [x,y] at hh
  have detects (b : ℝ) : ¬ (P b).r (e.symm x) (e.symm y) ↔ i.val < width (P b) := by
    rw [(he b).canonical.2.2, e.apply_symm_apply, e.apply_symm_apply]
    constructor
    · intro neg
      by_contra hlt
      apply neg
      intro j hj
      have neji : j ≠ i := by rintro rfl; exact hlt hj
      simp [x,y,neji]
    intro hi eq
    have hh := eq i hi
    simp [x,y] at hh
  have equiv : {b : ℝ | i.val < width (P b)} =
      {b : ℝ | ¬ (P b).r (e.symm x) (e.symm y)} := Set.ext fun b => (detects b).symm
  unfold times
  rw [equiv, h.separation _ _ ne, detects]

def Reads (P : ℝ → Setoid α) (e : α ≃ Word n) : Prop :=
  ∀ a x y, (P a).r x y ↔
    view (visible (times P) a) (e x) = view (visible (times P) a) (e y)

lemma Path.reads (h : Path P) (he : ∀ a, Adapted e (P a)) : Reads P e := by
  intro a x y
  rw [(he a).canonical.2.2]
  constructor
  · intro hs
    funext i
    exact hs i.val ((h.cut he i.val a).mp (Finset.mem_filter.mp i.property).2)
  intro eq i hi
  exact congrFun eq ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (h.cut he i a).mpr hi⟩⟩

theorem Path.coordinates [Finite α] (h : Path P) (size : Nat.card α = 2^n) :
    ∃ e : α ≃ Word n, Reads P e ∧ Antitone (times P : Fin n → ℝ) := by
  obtain ⟨e,he⟩ := adaptAll P size h.chain h.uniform
  refine ⟨e, h.reads he, ?_⟩
  intro i j ij
  exact (h.cut he _ _).mpr (lt_of_le_of_lt ij ((h.cut he j (times P j)).mp le_rfl))

/-- Two comonotone paths can be read in one labeling even when their
loss times interleave or coincide. -/
theorem Path.common [Finite α] {Q : ℝ → Setoid α} (h : Path P) (g : Path Q)
    (size : Nat.card α = 2^n) (cross : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) :
    ∃ e : α ≃ Word n, Reads P e ∧ Reads Q e := by
  let J := Sum.elim P Q
  have ch : ∀ a b, J a ≤ J b ∨ J b ≤ J a := by
    rintro (a|a) (b|b)
    · exact (le_total a b).imp (fun l => h.chain l) (fun l => h.chain l)
    · exact cross a b
    · exact (cross b a).symm
    · exact (le_total a b).imp (fun l => g.chain l) (fun l => g.chain l)
  have un : ∀ a, Uniform (J a) := by
    rintro (a|a)
    · exact h.uniform a
    exact g.uniform a
  obtain ⟨e,he⟩ := adaptFamily J size ch un
  exact ⟨e, h.reads (fun a => he (.inl a)), g.reads (fun a => he (.inr a))⟩

variable {r : Readings}

/-- The reading of a uniform chain exists and is independent of the
adapted labeling. The reference chart stays fixed during this comparison. -/
theorem Path.uniqueReading [Finite α] (h : Path P) (ref : α ≃ Word n)
    (C : Product (Fin n) F r) (half : ∀ s, r.overlap s = 1/2) :
    ∃! v : F, ∃ e : α ≃ Word n, Reads P e ∧
      v = C.move (e.symm.trans ref) (C.read (times P)) := by
  obtain ⟨e,he,_⟩ := h.coordinates ((Nat.card_congr ref).trans (cardWord n))
  refine ⟨C.move (e.symm.trans ref) (C.read (times P)), ⟨e,he,rfl⟩, ?_⟩
  rintro v ⟨g,hg,rfl⟩
  apply intrinsic C half
  intro a x y
  exact (hg a (ref.symm x) (ref.symm y)).symm.trans (he a _ _)

#print axioms Adapted.canonical
#print axioms Path.cut
#print axioms Path.coordinates
#print axioms Path.common
#print axioms Path.uniqueReading
end
end Graviterra.CubeAdapt
