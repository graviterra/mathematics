import TetraStereo.Combinatorics.FrameBridgeSupport

/-! # Ordinary constant-time loss paths

All relabelings inside an equal-time block preserve its path. The signed
three-bit symmetry is an instance of this fact. Outside the block,
every spectator has loss time zero.
-/
namespace Graviterra.Seed
open SignedOrbit SignedSelection
noncomputable section

def flatLoss (s : Finset ℕ) (d : ℝ) : PathSpace := fun t =>
  { r := fun x y => ∀ i, t ≤ (if i ∈ s then d else 0) → x i = y i
    iseqv := ⟨fun _ _ _ => rfl, fun e i hi => (e i hi).symm,
      fun e f i hi => (e i hi).trans (f i hi)⟩ }

def signTime (b : Bool) : ℝ := if b then 1 else -1

theorem framePath_unit (s : Finset ℕ) (b : Bool) :
    framePath (frame s 1 (fun _ => b) (fun _ => 1)) = flatLoss s (signTime b) := by
  funext t
  apply Setoid.ext
  intro x y
  exact framePath_frame s 1 (fun _ => b) (w := fun _ => 1) (fun _ => zero_le_one) x y t

theorem framePath_zero : framePath 0 = flatLoss ∅ 0 := by
  have e := framePath_unit ∅ true
  simpa [frame,flatLoss] using e

theorem framePath_mark (i : ℕ) (b : Bool) (q : ℚ) :
    framePath (point (mark i b q)) = flatLoss {i} (signTime b) := by
  have e := framePath_unit {i} b
  have u : point (mark i b q) = point (mark i b 0) := rfl
  rw [u]
  simpa [frame] using e

theorem flatLoss_fixed {s : Finset ℕ} {g : Perm} (h : Within s g.val) (d t : ℝ) :
    transport g (flatLoss s d t) = flatLoss s d t := by
  have keep {f : World → World} (hf : LocalMap s f) {x y : World}
      (e : (flatLoss s d t).r x y) : (flatLoss s d t).r (f x) (f y) := by
    intro i hi
    by_cases p : i ∈ s
    · exact hf.inside _ _ (fun j hj => e j (by simpa only [if_pos p, if_pos hj] using hi)) i p
    rw [hf.outside _ _ p,hf.outside _ _ p]
    exact e i hi
  apply Setoid.ext
  intro x y
  change (flatLoss s d t).r (g.val.symm x) (g.val.symm y) ↔ _
  exact ⟨fun e => by simpa using keep h.1 e,keep h.2⟩

theorem frame_triple (b : Bool) :
    triple b = frame {0,1,2} 1 (fun _ => b) (fun _ => 1) := by
  simp [frame,triple,Fin.sum_univ_succ]

theorem triple_on (b : Bool) : On {0,1,2} (triple b) := by
  rw [frame_triple]
  exact frame_on (Within.one _) (fun _ _ => zero_le_one)

theorem framePath_triple_fixed {g : Perm} (h : Within {0,1,2} g.val) (b : Bool) :
    framePath (actCode g (triple b)) = framePath (triple b) := by
  funext t
  rw [framePath_move g (triple_on b),frame_triple,framePath_unit]
  exact flatLoss_fixed h _ _

#print axioms framePath_unit
#print axioms framePath_zero
#print axioms framePath_mark
#print axioms flatLoss_fixed
#print axioms frame_triple
#print axioms triple_on
#print axioms framePath_triple_fixed
end
end Graviterra.Seed
