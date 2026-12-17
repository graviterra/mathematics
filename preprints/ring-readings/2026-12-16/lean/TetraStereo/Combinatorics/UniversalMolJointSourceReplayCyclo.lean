import TetraStereo.Combinatorics.UniversalMolJointSourceCount
import TetraStereo.Combinatorics.UniversalMolJointSourceReplayPlans
import TetraStereo.Combinatorics.UniversalMolJointSourceReplayPairs

/-!
# Three pairs of generated hydrogens

The three carbon rows follow from the source string, the unit-bond policy
and the twelve bend readings. An explicit table witnesses consistency
with every strict embedding guard. Every two solutions then match in
exactly one way if sibling hydrogen exchanges are permitted.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Replay.Cyclo
open HexagonStrip HexagonCage Atlas Atlas.Height Twins

private def recover : Stage → List (Constraint (Fin 9))
  | .ready (n := n) cs => if h : n = 9 then h ▸ cs else []
  | _ => []

def cs := recover (prepareM (triangle []) true "C1CC1").out

set_option maxHeartbeats 1000000 in
theorem compiled : (prepareM (triangle []) true "C1CC1").out = .ready cs := by
  rfl

def sibling : Fin 9 → Fin 9 := ![0,1,2,4,3,6,5,8,7]

/-- One full squared-distance table. The anchors are 0, 1, 2.
Sites 3, 5, 7 lie on one side of their plane and 4, 6, 8 on the other. -/
def D : Fin 9 → Fin 9 → ℚ :=
  ![![0,1,1,1,1,3,3,3,3],
    ![1,0,1,3,3,1,1,3,3],
    ![1,1,0,3,3,3,3,1,1],
    ![1,3,3,0,8/3,4,20/3,4,20/3],
    ![1,3,3,8/3,0,20/3,4,20/3,4],
    ![3,1,3,4,20/3,0,8/3,4,20/3],
    ![3,1,3,20/3,4,8/3,0,20/3,4],
    ![3,3,1,4,20/3,4,20/3,0,8/3],
    ![3,3,1,20/3,4,20/3,4,8/3,0]]

set_option maxHeartbeats 1500000 in
theorem witness : Global (liftQ D) cs :=
  (denseM_iff 0 D cs).mp (by decide +kernel)

theorem forced {p : Fin 9 → V} (hp : Realizes cs p) (x : Fin 9) (hx : x ∈ [0,1,2])
    (i : Fin 9) : table p x i = (D x i : ℝ) := by
  have all : ∀ x : Fin 9, x ∈ [0,1,2] → ∀ i, (forceM cs x i).out = some (D x i) := by
    decide +kernel
  exact forceM_sound cs x i p hp _ (all x hx i)

private theorem area_positive {p : Fin 9 → V} (hp : Realizes cs p) : 0 < area p 0 1 2 := by
  have r (i j : Fin 9) (hi : i ∈ [0,1,2]) (_hj : j ∈ [0,1,2]) :
      gram p 0 i j = ((D 0 i:ℝ) + D 0 j - D i j)/2 := by
    have h := polar p 0 i j
    rw [forced hp _ hi,forced hp _ (by simp),forced hp _ (by simp)] at h
    linarith
  unfold area
  rw [r 1 1 (by simp) (by simp),r 2 2 (by simp) (by simp),
    r 1 2 (by simp) (by simp),r 2 1 (by simp) (by simp)]
  rw [show D 0 1 = 1 by rfl,show D 0 2 = 1 by rfl,
    show D 1 2 = 1 by rfl,show D 2 1 = 1 by rfl,show D 1 1 = 0 by rfl,show D 2 2 = 0 by rfl]
  norm_num

theorem paired {p : Fin 9 → V} (hp : Realizes cs p) : Family p 0 1 2 sibling := by
  refine ⟨hp.1,area_positive hp,by decide +kernel,?_⟩
  intro x hx i
  have eq : ∀ x : Fin 9, x ∈ [0,1,2] → ∀ i, D x (sibling i) = D x i := by decide +kernel
  rw [forced hp x hx,forced hp x hx,eq x hx]

theorem one_geometry {p q : Fin 9 → V} (hp : Realizes cs p) (hq : Realizes cs q) :
    ∃! f : Equiv.Perm (Fin 9), Allowed sibling f ∧ Proper p (q ∘ f) := by
  refine match_perm (paired hp) (paired hq) ⟨3,by decide +kernel⟩ ?_
  intro x hx i
  rw [forced hp x hx,forced hq x hx]

assert_kernel_only compiled
assert_kernel_only witness
assert_kernel_only forced
assert_kernel_only paired
assert_kernel_only one_geometry

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Replay.Cyclo
