import TetraStereo.Combinatorics.FrameBridgeMeasures

/-! # Interface on ordinary supported paths

Neither the seed code syntax, the controlled gate, joint scaling,
convolution witnesses at harmonic stages, nor signed bit orbits are
part of this interface. All its geometric laws are required only on
paths with finite supports and the zero-time spectator convention.
-/
namespace Graviterra.Seed
open RankForcing SignedOrbit MeasureTheory
noncomputable section

variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]

inductive PathBlock (T : Table U W) (F : PathSpace → Flag U) (s : Finset ℕ) :
    ∀ {n}, U n → Prop
  | zero (k) : PathBlock T F s (T.zero k)
  | all (k) : PathBlock T F s (T.all k)
  | gen {P} (p : ℝ) : LocalPath s P → PathBlock T F s (F P p)
  | meet {k} {a b : U k} : PathBlock T F s a → PathBlock T F s b → PathBlock T F s (T.meet a b)
  | join {k} {a b : U k} : PathBlock T F s a → PathBlock T F s b → PathBlock T F s (T.join a b)
  | push {k j} {a : U k} (t : Fin j → Fin k → ℚ) :
      PathBlock T F s a → PathBlock T F s (T.push t a)
  | pull {k j} {a : U j} (t : Fin j → Fin k → ℚ) :
      PathBlock T F s a → PathBlock T F s (T.pull t a)

def oneAxis (b : Bool) := flatLoss {0} (signTime b)

/-- A rational table of paths with elementary laws on one bit.
The two signed measurements are at times ±1 in bit normalization. -/
structure PathTable (T : Table U W) where
  zero : ∀ k, T.r (T.zero k) = 0
  F : PathSpace → Flag U
  anti : ∀ {s P}, LocalPath s P → Antitone fun p => T.raw (F P p)
  neutral : ∀ p, F (flatLoss ∅ 0) p = if p ≤ 0 then T.all 1 else T.zero 1
  hom : ∀ {s P} {c : ℝ}, LocalPath s P → 0 < c → ∀ p, F (rescale c P) p = F P (p/c)
  combine : Flag U → Flag U → Flag U
  combine_eq : ∀ {s t P Q}, Disjoint s t → LocalPath s P → LocalPath t Q →
    F (disjointJoin P Q) = combine (F P) (F Q)
  meet_le : ∀ {s t P Q}, Disjoint s t → LocalPath s P → LocalPath t Q →
    ∀ p q : ℝ, T.raw (F P p) ⊓ T.raw (F Q q) ≤ T.raw (combine (F P) (F Q) (p+q))
  move : Perm → Motion T
  act : ∀ {s P}, LocalPath s P → ∀ g p, (move g).f (F P p) = F (fun r => transport g (P r)) p
  prod : ∀ {s t : Finset ℕ} {k j} {a : U k} {b : U j},
    Disjoint s t → PathBlock T F s a → PathBlock T F t b → T.r (T.box a b) = T.r a * T.r b
  law : PathSpace → PathSpace → Measure Plane
  prob : ∀ {s t P Q}, LocalPath s P → LocalPath t Q → IsProbabilityMeasure (law P Q)
  cuts : ∀ {s t P Q}, LocalPath s P → LocalPath t Q → Measures T (F P) (F Q) (law P Q)
  add : ∀ {s t P Q R S}, Disjoint s t →
    LocalPath s P → LocalPath s Q → LocalPath t R → LocalPath t S →
    law (disjointJoin P R) (disjointJoin Q S) = plus (law P Q) (law R S)
  mean : ∀ b, (∫ z, z.1 ∂law (oneAxis b) (oneAxis (!b))) = 0
  energy : ∀ b, (∫ z, z.1^2 ∂law (oneAxis b) (oneAxis (!b))) = 1
  distance : ∀ b, (∫ z, (z.1-z.2)^2 ∂law (oneAxis b) (oneAxis (!b))) = 4

namespace PathTable
variable {T : Table U W} (M : PathTable T)
  {s : Finset ℕ} {a : Code}

def flags (a : Code) := M.F (world a)
def joint (a b : Code) := M.law (world a) (world b)

instance joint_prob (a b : Code) : IsProbabilityMeasure (M.joint a b) :=
  M.prob (world_supported a).choose_spec (world_supported b).choose_spec

theorem measures (a b : Code) : Measures T (M.flags a) (M.flags b) (M.joint a b) :=
  M.cuts (world_supported a).choose_spec (world_supported b).choose_spec

theorem act_flags (g : Perm) (a : Code) (p : ℝ) :
    (M.move g).f (M.flags a p) = M.flags (actCode g a) p := by
  rw [flags,flags,world_move]
  exact M.act (world_supported a).choose_spec _ _

theorem joint_move (g : Perm) (a b : Code) :
    M.joint (actCode g a) (actCode g b) = M.joint a b :=
  ((M.measures a b).transfer (M.measures _ _) (M.move g) (M.act_flags _ _) (M.act_flags _ _)).symm

theorem scales (h : On s a) {c : ℝ} (hc : 0 ≤ c) :
    M.flags (c • a) = cutScale T c (M.flags a) := by
  funext p
  rcases hc.eq_or_lt with rfl|hc
  · rw [zero_smul,flags,world_zero,M.neutral,cutScale,if_neg (lt_irrefl _)]
  rw [flags,world_scale h hc.le,M.hom h.world_local hc,cutScale,if_pos hc]
  rfl

theorem joint_scale {t : Finset ℕ} {b : Code} (ha : On s a) (hb : On t b) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    M.joint (c • a) (d • b) = (M.joint a b).map fun z => (c*z.1,d*z.2) := by
  apply (M.measures a b).dilate hc hd _ (M.zero 1)
  rw [← M.scales ha hc,← M.scales hb hd]
  exact M.measures _ _

theorem at_origin : M.joint 0 0 = Measure.dirac 0 := by
  have e := M.joint_scale (On.zero ∅) (On.zero ∅) (c := 0) (d := 0) le_rfl le_rfl
  rw [zero_smul] at e
  simpa [Measure.map_const] using e

theorem joint_self (h : On s a) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    M.joint (c • a) (d • a) = atom ((M.joint a a).map Prod.fst) c d := by
  rw [M.joint_scale h h hc hd]
  exact (M.measures a a).atom_eq (M.anti h.world_local) _ _

theorem block {k} {x : U k} (h : FromBlock T M.flags s x) : PathBlock T M.F s x := by
  induction h with
  | zero k => exact .zero _
  | all k => exact .all _
  | gen p a => exact .gen p a.world_local
  | join _ _ x y => exact .join x y
  | meet _ _ x y => exact .meet x y
  | push t _ h => exact .push t h
  | pull t _ h => exact .pull t h

#print axioms joint_move
#print axioms scales
#print axioms joint_scale
#print axioms at_origin
#print axioms joint_self
#print axioms block
end PathTable
end
end Graviterra.Seed
