import TetraStereo.Combinatorics.FrameBridgeFactor

/-! # Intrinsic paths and extensional coded bases

This equivalence locates the remaining existence question. No invariance of
the law is required besides the cut identities of the original coded base.
-/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection MeasureTheory
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
    {T : Table U W} {B : Base T} {s t : Finset ℕ} {a b : Code}

def Descends.table (h : Descends B) : PathTable T where
  zero := B.zero
  F P := B.F (representative P)
  anti u := by
    obtain ⟨a,ha,rfl⟩ := localPath_iff.mp u
    simp only [h.flag ha]
    exact B.anti ha
  neutral p := by
    rw [← framePath_zero,h.flag (On.zero ∅),h.neutral]
  hom u hc p := by
    obtain ⟨a,ha,rfl⟩ := localPath_iff.mp u
    have e := world_scale ha hc.le
    rw [(On.scale hc.le ha).world_eq,ha.world_eq] at e
    rw [← e,h.flag (On.scale hc.le ha),h.flag ha,B.hom ha hc]
  combine := B.combine
  combine_eq d u v := by
    obtain ⟨a,ha,rfl⟩ := localPath_iff.mp u
    obtain ⟨b,hb,rfl⟩ := localPath_iff.mp v
    have e := world_add d ha hb
    rw [(On.add d ha hb).world_eq,ha.world_eq,hb.world_eq] at e
    rw [← e,h.flag (On.add d ha hb),h.flag ha,h.flag hb,B.plus_eq d ha hb]
  meet_le d u v p q := by
    obtain ⟨a,ha,rfl⟩ := localPath_iff.mp u
    obtain ⟨b,hb,rfl⟩ := localPath_iff.mp v
    rw [h.flag ha,h.flag hb,← B.plus_eq d ha hb]
    exact B.sum d ha hb p q
  move := B.move
  act u g p := by
    obtain ⟨a,ha,rfl⟩ := localPath_iff.mp u
    obtain ⟨_,hg⟩ := (admitted_move g a).mpr ⟨_,ha⟩
    rw [← funext (framePath_move g ha),h.flag ha,h.flag hg,B.act]
  prod d u v := B.prod d (h.grades u) (h.grades v)
  law P Q := B.law (representative P) (representative Q)
  prob u v := by
    obtain ⟨a,ha,rfl⟩ := localPath_iff.mp u
    obtain ⟨b,hb,rfl⟩ := localPath_iff.mp v
    rw [h.cross ha hb]
    exact B.cross_prob ha hb
  cuts u v := by
    obtain ⟨a,ha,rfl⟩ := localPath_iff.mp u
    obtain ⟨b,hb,rfl⟩ := localPath_iff.mp v
    rw [h.cross ha hb,h.flag ha,h.flag hb]
    exact B.cuts (ha.mono Finset.subset_union_left) (hb.mono Finset.subset_union_right)
  add d u v w z := by
    obtain ⟨a,ha,rfl⟩ := localPath_iff.mp u
    obtain ⟨b,hb,rfl⟩ := localPath_iff.mp v
    obtain ⟨c,hc,rfl⟩ := localPath_iff.mp w
    obtain ⟨e,he,rfl⟩ := localPath_iff.mp z
    have m := world_add d ha hc
    have n := world_add d hb he
    rw [(On.add d ha hc).world_eq,ha.world_eq,hc.world_eq] at m
    rw [(On.add d hb he).world_eq,hb.world_eq,he.world_eq] at n
    rw [← m,← n,h.cross (On.add d ha hc) (On.add d hb he),h.cross ha hb,h.cross hc he]
    exact B.add d ha hb hc he
  mean b := by rw [h.axes]; exact B.first _
  energy b := by rw [h.axes]; exact B.unit _
  distance b := by rw [h.axes]; exact B.dist _

theorem pathTable_iff : Nonempty (PathTable T) ↔ ∃ B : Base T, Descends B :=
  ⟨fun ⟨M⟩ => ⟨M.toBase,M.descends⟩,fun ⟨_,h⟩ => ⟨h.table⟩⟩

#print axioms Descends.table
#print axioms pathTable_iff
end
end Graviterra.Seed
