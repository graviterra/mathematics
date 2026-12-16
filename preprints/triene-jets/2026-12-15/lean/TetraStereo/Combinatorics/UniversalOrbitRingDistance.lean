import TetraStereo.Combinatorics.UniversalOrbitRingMetric
import TetraStereo.Combinatorics.UniversalOrbitTopology

/-! # Length and clearance bounds for every finite chain of trienes

Each retained atom uses the same coordinates as in the three E readings.
Only the two deleted hydrogens at a junction are excluded from its pair
test. The geometry asserts distance bounds, not energetic stability.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip
noncomputable section

variable {n : ℕ}

def point (a : Address n) : V := positions (coord a.1) a.2

private theorem limits_comm (i j o : ℕ) (s : Bool) : limits i j o s = limits j i o s := by
  unfold limits
  split_ifs <;> first | rfl | omega | grind

private theorem grid_bound {k l : Fin n} {i j : Fin 66}
    (ha : Present (k,i)) (hb : Present (l,j)) (h : (k,i) ≠ (l,j)) (hkl : k.val ≤ l.val) :
    Within (limits i j (bond (k,i) (l,j)) (decide (k = l)))
      (squareLen (block l j - block k i)) := by
  by_cases e : k = l
  · subst l
    have hij : i ≠ j := fun t => h (by rw [t])
    rw [same_bond ha hb,same_grid,decide_eq_true rfl]
    exact intra i j hij
  have rev : forward (l,j) (k,i) = 0 := by
    simp [forward,show l.val + 1 ≠ k.val by omega]
  rw [off_block e ha hb,rev,add_zero,decide_eq_false e]
  by_cases hnext : k.val + 1 = l.val
  · have left : i.val ≠ 30 := ha.1.resolve_right (not_not.mpr (by dsimp; omega))
    have right : j.val ≠ 41 := hb.2.resolve_right (not_not.mpr (by dsimp; omega))
    have f : forward (k,i) (l,j) = link i j := by simp [forward,link,hnext]
    rw [f,← hnext,next_grid]
    exact inter i j left right
  have f : forward (k,i) (l,j) = 0 := by simp [forward,hnext]
  rw [f]
  have far := far_grid (k := k.val) (l := l.val) (by omega) i j
  simp only [limits,show (0:ℕ) ≠ 2 by decide,show (0:ℕ) ≠ 1 by decide,if_false]
  split_ifs <;> simp only [Within,ne_eq,not_true_eq_false,false_implies,and_true] <;>
    (apply le_trans _ far; decide)

/-- Actual distances in Å, for every pair of different live atoms on the
graph. The nonzero upper bounds apply precisely to bonded pairs. -/
theorem clearance {a b : Address n} (ha : Present a) (hb : Present b) (h : a ≠ b) :
    let r := limits a.2 b.2 (bond a b) (decide (a.1 = b.1))
    (r.1 : ℝ)/10000 ≤ dist (point a) (point b) ∧
      (r.2 ≠ 0 → dist (point a) (point b) ≤ (r.2 : ℝ)/10000) := by
  rcases a with ⟨k,i⟩
  rcases b with ⟨l,j⟩
  rcases le_total k.val l.val with c|c
  · exact within_metric dist_nonneg (metric k i l j) (grid_bound ha hb h c)
  have m := within_metric dist_nonneg (metric l j k i) (grid_bound hb ha h.symm c)
  rw [limits_comm,comm,dist_comm,show decide (l = k) = decide (k = l) by simp [eq_comm]] at m
  exact m

theorem separated {a b : Address n} (ha : Present a) (hb : Present b) (h : a ≠ b) :
    (108 : ℝ)/100 ≤ dist (point a) (point b) := by
  refine le_trans ?_ (clearance ha hb h).1
  unfold limits
  split_ifs <;> norm_num

theorem injective (n : ℕ) :
    Function.Injective (fun a : {a : Address n // Present a} => point a.val) := by
  intro a b e
  apply Subtype.ext
  by_contra h
  have bound := separated a.property b.property h
  change point a.val = point b.val at e
  rw [e,dist_self] at bound
  norm_num at bound

assert_kernel_only clearance
assert_kernel_only separated
assert_kernel_only injective
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
