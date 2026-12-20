import TetraStereo.Combinatorics.FrameBridgeFlat
import TetraStereo.Combinatorics.SeedEmbeddingLaws

/-! # A total coding map with exact world symmetries

Only paths admitting a finite support are ever used. A code without a
support goes to the neutral path. Its entire orbit is unsupported too,
so this convention respects the unconditional equivariance requirement.
-/
namespace Graviterra.Seed
open SignedOrbit SignedSelection
noncomputable section

variable {s t : Finset ℕ} {a b : Code}

def admitted (a : Code) := ∃ s, On s a

theorem admitted_move (g : Perm) (a : Code) :
    admitted (actCode g a) ↔ admitted a := by
  have send (k : Perm) (x : Code) : admitted x → admitted (actCode k x) := by
    rintro ⟨s,h⟩
    obtain ⟨u,hu⟩ := k.property
    exact ⟨s ∪ u,On.relabel (hu.mono Finset.subset_union_right)
      (On.mono Finset.subset_union_left h)⟩
  refine ⟨fun h => ?_,send g a⟩
  have r := send g⁻¹ _ h
  have inv : actCode g⁻¹ (actCode g a) = a := by
    ext l
    change a ((rename g).symm ((rename g⁻¹).symm l)) = a l
    rw [show (rename g).symm ((rename g⁻¹).symm l) =
      (rename g⁻¹ * rename g).symm l from rfl,← rename_mul,inv_mul_cancel,rename_one]
    rfl
  rwa [inv] at r

open scoped Classical in
def world (a : Code) : PathSpace := if admitted a then framePath a else framePath 0

theorem On.world_eq (h : On s a) : world a = framePath a := by
  unfold world
  exact if_pos ⟨s,h⟩

theorem On.world_local (h : On s a) : LocalPath s (world a) :=
  h.world_eq.symm ▸ h.localPath

theorem world_supported (a : Code) : ∃ s, LocalPath s (world a) := by
  unfold world
  split
  · rename_i h
    obtain ⟨s,hs⟩ := h
    exact ⟨s,hs.localPath⟩
  exact ⟨∅,(On.zero _).localPath⟩

theorem world_move (g : Perm) (a : Code) :
    world (actCode g a) = fun r => transport g (world a r) := by
  by_cases h : admitted a
  · obtain ⟨s,h⟩ := h
    obtain ⟨u,hu⟩ := (admitted_move g a).mpr ⟨s,h⟩
    rw [hu.world_eq,h.world_eq]
    exact funext (framePath_move g h)
  have e : ¬admitted (actCode g a) := mt (admitted_move g a).mp h
  simp only [world,if_neg e,if_neg h]
  funext r
  simpa only [map_zero] using framePath_move g (On.zero ∅) r

def rescale (c : ℝ) (P : PathSpace) : PathSpace :=
  if 0 < c then fun r => P (r/c) else flatLoss ∅ 0

def disjointJoin (P Q : PathSpace) : PathSpace :=
  fun r => if 0 < r then P r ⊓ Q r else P r ⊔ Q r

theorem world_zero : world 0 = flatLoss ∅ 0 := (On.zero ∅).world_eq.trans framePath_zero

theorem world_scale (h : On s a) {c : ℝ} (hc : 0 ≤ c) :
    world (c • a) = rescale c (world a) := by
  rcases hc.eq_or_lt with rfl|p
  · rw [zero_smul,world_zero,rescale,if_neg (lt_irrefl _)]
  rw [(On.scale p.le h).world_eq,h.world_eq,rescale,if_pos p]
  exact funext (framePath_scale a p)

theorem world_add (d : Disjoint s t) (ha : On s a) (hb : On t b) :
    world (a+b) = disjointJoin (world a) (world b) := by
  rw [(On.add d ha hb).world_eq,ha.world_eq,hb.world_eq]
  exact funext (framePath_add d ha hb)

theorem world_gate (b : Bool) : world (actCode gate (triple b)) = world (triple b) := by
  rw [(On.relabel (g := gate) gate_within (triple_on b)).world_eq,(triple_on b).world_eq]
  exact framePath_triple_fixed gate_within b

theorem onPoint (l : Label) : admitted (point l) :=
  (supported_exists l).imp fun _ h => On.basic h

theorem axisMove (j : ℕ) : ∃ g : Perm, ∀ b : Bool,
    actCode g (point (mark 0 b 0)) = point (mark j b 0) := by
  let e := (Equiv.swap 0 j).toEmbedding
  obtain ⟨g,hg⟩ := plant_exists e {0}
  refine ⟨g,fun b => ?_⟩
  rw [movePoint,← embed_eq (mark_supported (Finset.mem_singleton_self _) _ _) hg,embed_mark]
  rw [show e 0 = j from Equiv.swap_apply_left _ _]

#print axioms admitted_move
#print axioms world_supported
#print axioms world_move
#print axioms world_scale
#print axioms world_add
#print axioms world_gate
#print axioms axisMove
end
end Graviterra.Seed
