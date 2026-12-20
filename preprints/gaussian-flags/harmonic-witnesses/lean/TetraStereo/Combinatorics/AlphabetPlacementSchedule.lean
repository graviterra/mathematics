import TetraStereo.Combinatorics.AlphabetPlacementEvents

/-!
# A finite expression giving the path at every real threshold

Only the loss times of the original finite path and the two auxiliary
clocks enter the expression. Different source and copy formats, different
word lengths and different placements use exactly the same expression.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet Expression Real SignedSelection SignedOrbit
open scoped Classical
noncomputable section

def stepAt (r : ℝ) : Option ℝ → ℝ
  | none => 1
  | some t => if t ≤ r then 1 else 0

private theorem compareEval (ts : List ℝ) (a : ℝ)
    (w u : ℝ → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (r s : ℝ)
    (h : ∀ i ∈ ts, w i * stepAt r (some i) = u i * stepAt s (some i)) :
    (word a w hw ts).eval (stepAt r) = (word a u hu ts).eval (stepAt s) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    exact congrArg₂ (· + ·) (h t List.mem_cons_self)
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

structure Schedule (S : Finset ℝ) where
  start : ℝ
  weight : ℝ → ℝ
  positive : ∀ i, 0 ≤ weight i
  times : List ℝ
  used : ∀ i ∈ times, i ∈ S
  exactAt : ∀ r ∈ S, (word start weight positive times).eval (stepAt r) = r

theorem scheduleExists (S : Finset ℝ) : Nonempty (Schedule S) := by
  induction S using Finset.induction_on_max with
  | h0 => exact ⟨0,fun _ => 0,fun _ => le_rfl,[],by simp,by simp⟩
  | step t s lt ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · refine ⟨t,fun _ => 0,fun _ => le_rfl,[],by simp,?_⟩
      intro r hr
      have e : r = t := by simpa using hr
      subst r
      exact mul_one t
    obtain ⟨p⟩ := ih
    let m := s.max' ne
    have hm : m ∈ s := Finset.max'_mem _ _
    let w := fun i => if i = t then t - m else p.weight i
    have hw : ∀ i, 0 ≤ w i := by
      intro i
      unfold w
      split
      · exact sub_nonneg.mpr (lt m hm).le
      · exact p.positive _
    refine ⟨p.start,w,hw,t :: p.times,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (p.used _ hi)
    intro r hr
    change w t * stepAt r (some t) + (word p.start w hw p.times).eval (stepAt r) = r
    rcases Finset.mem_insert.mp hr with rfl|hr
    · have e := compareEval p.times p.start w p.weight hw p.positive r m (by
        intro i hi
        have k := p.used i hi
        have il : i ≤ m := Finset.le_max' _ _ k
        simp [w,(lt i k).ne,stepAt,(lt i k).le,il])
      rw [e,p.exactAt _ hm]
      simp [stepAt,w]
    · have e := compareEval p.times p.start w p.weight hw p.positive r r (by
        intro i hi
        simp [w,(lt i (p.used i hi)).ne])
      rw [e,p.exactAt _ hr]
      simp [stepAt,not_le.mpr (lt r hr)]

variable {A X : Type} {v : ℝ → A → X} {first : ℝ} {S : Finset ℝ}

def separated (v : ℝ → A → X) (x y : A) : Option ℝ → ℝ
  | none => 1
  | some t => if v t x = v t y then 0 else 1

def Describes (v : ℝ → A → X) (x : Expression) (c : ℝ) : Prop :=
  ∀ a b, a ≠ b → ∀ t, v (t*c) a ≠ v (t*c) b ↔ t ≤ x.eval (separated v a b)

def Schedule.form (s : Schedule S) := word s.start s.weight s.positive s.times

theorem Schedule.describes (s : Schedule S) (h : Covers S v) (p : LossPath v first)
    {n : ℕ} (hn : 0 < n) : Describes v (s.form.normed n) (√(n:ℝ)) := by
  intro a b ne t
  have eq : separated v a b = stepAt (boundary v a b) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      by_cases k : v i a = v i b
      · simp [separated,stepAt,k,← p.last ne i]
      · simp [separated,stepAt,k,(p.last ne i).mp k]
  rw [p.last ne,eq,normed,eval,form,s.exactAt _ (h.last p ne),one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity : 0 < √(n:ℝ))]

namespace Diagram
variable {d : ℕ} {q : Fin d → ℕ} (D : Diagram q)

theorem allStages (j : Index q) {v : ℝ → (D.toFormat j).space → X} {first : ℝ}
    (h : LossPath v first) :
    ∃ s : Schedule (events v first), ∀ {n : ℕ} (_ : 0 < n)
      {f : ∀ i : Index q, D.source n i.1 ≃ D.target n i}
      (P : Layout q (D.source n) (D.target n) f),
      Describes (D.original P j v first) (s.form.normed n) (√(n:ℝ)) ∧
      Describes (D.moved P j v first) (s.form.normed n) (√(n:ℝ)) := by
  obtain ⟨s⟩ := scheduleExists (events v first)
  refine ⟨s,?_⟩
  intro n hn f P
  obtain ⟨a,b⟩ := D.commonEvents P j h
  exact ⟨s.describes a (((D.fromFormat j).codedPath n (D.width n j.1)
    (h.pull (D.move j.1 j.2))).pull (P.left j.1)) hn,
    s.describes b (((D.toFormat j).codedPath n (D.width n j.1) h).pull (D.transported P j)) hn⟩
end Diagram

#print axioms scheduleExists
#print axioms Schedule.describes
#print axioms Diagram.allStages
end
end Graviterra.AlphabetPlacement
