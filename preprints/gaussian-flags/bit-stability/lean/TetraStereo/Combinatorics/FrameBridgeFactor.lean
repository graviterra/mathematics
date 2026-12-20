import TetraStereo.Combinatorics.FrameBridgeTotal

/-! # Factoring a coded table through its intrinsic paths

It suffices to test the flags for path invariance. Cross laws are then
forced on each fiber, even when the two chosen supports differ.
-/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection MeasureTheory Set
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
    {T : Table U W} {B : Base T} {s t : Finset ℕ} {a b : Code}

structure Descends (B : Base T) : Prop where
  neutral : ∀ p, B.F 0 p = if p ≤ 0 then T.all 1 else T.zero 1
  respect : ∀ {s t a b}, On s a → On t b → framePath a = framePath b → B.F a = B.F b

theorem PathTable.descends (M : PathTable T) : Descends M.toBase where
  neutral p := by
    change M.F (world 0) p = _
    rw [world_zero,M.neutral]
  respect ha hb e := by
    change M.F (world _) = M.F (world _)
    rw [ha.world_eq,hb.world_eq,e]

open scoped Classical in
def representative (P : PathSpace) : Code :=
  if h : ∃ a, admitted a ∧ framePath a = P then h.choose else 0

theorem rep_spec (ha : On s a) :
    admitted (representative (framePath a)) ∧ framePath (representative (framePath a)) = framePath a := by
  have e : ∃ b, admitted b ∧ framePath b = framePath a := ⟨a,⟨s,ha⟩,rfl⟩
  rw [representative,dif_pos e]
  exact e.choose_spec

namespace Descends
variable (h : Descends B)
include h

theorem flag (ha : On s a) : B.F (representative (framePath a)) = B.F a :=
  h.respect (rep_spec ha).1.choose_spec ha (rep_spec ha).2

theorem cross (ha : On s a) (hb : On t b) :
    B.law (representative (framePath a)) (representative (framePath b)) = B.law a b := by
  have ra := (rep_spec ha).1.choose_spec
  have rb := (rep_spec hb).1.choose_spec
  haveI := B.cross_prob ra rb
  haveI := B.cross_prob ha hb
  have both {i j x y} (u : On i x) (v : On j y) :=
    B.cuts (u.mono (Finset.subset_union_left (s₂ := j))) (v.mono Finset.subset_union_right)
  apply Replication.ext_tails
  intro x y
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have m := (both ra rb).both x y
  rw [h.flag ha,h.flag hb] at m
  exact m.symm.trans ((both ha hb).both _ _)

theorem grades {k} {x : U k} (u : PathBlock T (fun P => B.F (representative P)) s x) :
    FromBlock T B.F s x := by
  induction u with
  | zero k => exact .zero _
  | all k => exact .all _
  | gen p a =>
    obtain ⟨b,hb,rfl⟩ := localPath_iff.mp a
    rw [h.flag hb]
    exact .gen p hb
  | join _ _ x y => exact .join x y
  | meet _ _ x y => exact .meet x y
  | push t _ h => exact .push t h
  | pull t _ h => exact .pull t h

theorem axes (b : Bool) : B.law (representative (oneAxis b)) (representative (oneAxis (!b))) = B.P b := by
  have u (e : Bool) := On.basic (mark_supported (Finset.mem_singleton_self 0) e 0)
  unfold oneAxis
  rw [← framePath_mark 0 b 0,← framePath_mark 0 (!b) 0,h.cross (u b) (u (!b))]
  have r := B.dual 1 0 b 1 zero_le_one
  simpa [rename_one] using r

#print axioms PathTable.descends
#print axioms flag
#print axioms cross
#print axioms grades
#print axioms axes
end Descends
end
end Graviterra.Seed
