import TetraStereo.Combinatorics.SeedTable
import TetraStereo.Combinatorics.SeedTransport

/-! Every successful rectangle lies in the actual sum cut by repeated
two-flag addition. The same argument works for every mesh at once. -/
namespace Graviterra.Seed
open RankForcing RankForcing.Table SignedOrbit SignedSelection CopyGrid
  Harmonic MeasureTheory Set
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Table U W} {x : Label → U 1}

abbrev Flag (U : ℕ → Type) := ℝ → U 1

/-- The accumulator starts at zero, adds one flag at a time and ends
at a decreasing flag. The intermediate flags need only obey the cut
inclusion for addition. They can have arbitrary atoms. -/
inductive Steps (T : Table U W) (x : Label → U 1) (Z : Flag U) :
    List (Axis Label) → Flag U → Prop
  | done (anti : Antitone fun p => T.raw (Z p)) : Steps T x Z [] Z
  | step {l : List (Axis Label)} {F G : Flag U} {Y : Axis Label}
      (add : ∀ (a : ℝ) (b : ℚ), T.raw (F a) ⊓ T.raw (T.run x (Y b)) ≤ T.raw (G (a+b)))
      (rest : Steps T x Z l G) : Steps T x Z (Y::l) F

def Total (T : Table U W) (x : Label → U 1) (l : List (Axis Label)) (Z : Flag U) :=
  ∃ F, T.raw (T.all 1) ≤ T.raw (F 0) ∧ Steps T x Z l F

theorem meshBelow (x : Label → U 1) (f : ℤ → Term Label 1) (ks : List ℤ)
    (z : U 1) (h : ∀ k, T.raw (T.run x (f k)) ≤ T.raw z) :
    T.raw (T.run x (meshJoin f ks)) ≤ T.raw z := by
  rw [evaluates,meshLe]
  exact fun k _ => by rw [← evaluates]; exact h k

theorem Steps.fits {l : List (Axis Label)} {F Z : Flag U} (h : Steps T x Z l F)
    (m q : ℕ) (p v : ℚ) (a : Term Label 1) (ha : T.raw (T.run x a) ≤ T.raw (F v)) :
    T.raw (T.run x (walk m (pass q p) l v a)) ≤ T.raw (Z (Real.sqrt q * p)) := by
  induction h generalizing v a with
  | done anti =>
    rw [walk]
    split
    · rename_i ok
      exact ha.trans (anti ((pass_iff _ _ _).mp ok))
    · rw [run,T.rawZero]
      exact bot_le
  | @step l F G Y add rest ih =>
    rw [walk]
    apply meshBelow
    intro k
    apply ih
    rw [run,T.rawMeet,Rat.cast_add]
    exact (inf_le_inf_right _ ha).trans (add _ _)

theorem Total.fits {l : List (Axis Label)} {Z : Flag U} (h : Total T x l Z)
    (m : ℕ) (p : ℚ) :
    T.raw (T.run x (grid m l p)) ≤ T.raw (Z (Real.sqrt l.length * p)) := by
  obtain ⟨F,initial,steps⟩ := h
  exact steps.fits m _ p 0 (.all 1) (by rw [Rat.cast_zero]; exact initial)

lemma distanceInside {a b : U 1} (h : T.raw a ≤ T.raw b) :
    T.d b a = T.r b - T.r a := by
  have e : T.r (T.meet b a) = T.r a :=
    T.congr (by rw [T.rawMeet,inf_eq_right.mpr h])
  rw [d,T.zeroOfLe h,add_zero,loss,e]

lemma gateBelow {s : Bool} {Z : Flag U} (h : Total T x (List.ofFn (three s)) Z) (m : ℕ) :
    T.raw (T.run x (gateGrid s 1 m)) ≤ T.raw (Z 0) := by
  rw [evaluates,← sameThree,← evaluates]
  simpa using h.fits m 0

lemma gateJoin {s : Bool} {Z : Flag U} (h : Total T x (List.ofFn (three s)) Z)
    (g : Motion T) (act : ∀ l, x (rename gate l) = g.f (x l))
    (fixed : g.f (Z 0) = Z 0) (m : ℕ) :
    T.r (T.run x (.join (gateGrid s 1 m) (gateGrid s gate m))) ≤ T.r (Z 0) := by
  let A := T.run x (gateGrid s 1 m)
  have sub : T.raw A ≤ T.raw (Z 0) := gateBelow h m
  have e : ∀ {n} (a : Term Label n), T.run x (Term.rename (rename gate) a) = g.f (T.run x a) := by
    intro n a
    induction a <;> simp only [Term.rename,run,g.zero,g.all,g.meet,g.join,g.push,g.pull, *]
  have eq : T.r (T.join (g.f A) (Z 0)) = T.r (Z 0) := by
    have r := g.rank (T.join A (Z 0))
    rw [g.join,fixed] at r
    exact r.trans (T.congr (by rw [T.rawJoin,sup_eq_right.mpr sub]))
  rw [run,← renameGate gate,e,← eq]
  apply T.mono
  rw [T.rawJoin,T.rawJoin,sup_comm]
  exact sup_le_sup le_rfl sub

#print axioms Total.fits
#print axioms gateJoin
end
end Graviterra.Seed
