import TetraStereo.Combinatorics.UniversalMolJointDenseFlat
import TetraStereo.Combinatorics.UniversalMolJointCountPose

/-!
# Counting all proper poses when the squared distances are forced

A forced table is conditional. Every realization must give that table,
but it may be impossible to realize it. Check feasibility first. A second
proper pose then exists precisely when every input row is invariant under
inversion and the sites span three dimensions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open HexagonStrip HexagonCage HexagonCage.Runtime Universal.Flip.Fan

variable {n : ℕ} (o : Fin n) (D : Fin n → Fin n → ℚ) (cs : List (Constraint (Fin n)))

private def reversible : Constraint (Fin n) → Bool
  | .hand _ _ _ _ _ => false
  | _ => true

private theorem reversible_iff (c : Constraint (Fin n)) :
    reversible c = true ↔ Atlas.IsMetric c := by
  cases c <;> simp [reversible,Atlas.IsMetric]

/-- Does inversion give a second admissible proper pose? -/
def secondM : Meter Bool :=
  (flatM o D).both (forAll cs fun c => unitOp (reversible c)) fun flat all => !flat && all

theorem secondM_iff {p : Fin n → V} (hp : Realizes cs p)
    (e : ∀ i j, ‖p i-p j‖^2 = (D i j : ℝ)) :
    (secondM o D cs).out = true ↔ ¬ Proper p (-p) ∧ Realizes cs (-p) := by
  simp only [secondM,Meter.both,forAll,unitOp,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,flatM_iff o e,List.all_eq_true,reversible_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    refine ⟨fun i j hij => hp.1 (neg_injective hij),fun c hc => ?_⟩
    exact (Atlas.metric_neg (h c hc) p).mpr (hp.2 c hc)
  intro hn c hc
  exact by_contra fun bad => Atlas.exclusive bad (hp.2 c hc) (hn.2 c hc)

def denseCountM : Meter ℕ :=
  (Atlas.denseM o D cs).next fun fit =>
    if fit then (secondM o D cs).localOp fun two => if two then 2 else 1
    else unitOp 0

def denseCountCost (n m : ℕ) := Atlas.inspectCost n m + 7*n + 2*m + 12

theorem denseCountM_steps : (denseCountM o D cs).steps ≤ denseCountCost n cs.length := by
  have test := Atlas.denseM_steps o D cs
  have flat := flatM_steps o D
  simp only [denseCountM,denseCountCost,Meter.next]
  split
  · simp only [secondM,Meter.localOp,Meter.both,forAll,unitOp,cells_const,loop]
    omega
  simp only [unitOp]
  omega

theorem denseCountM_spec (h : ∀ p, Realizes cs p → ∀ i j, ‖p i-p j‖^2 = (D i j : ℝ)) :
    count cs = some (denseCountM o D cs).out := by
  simp only [denseCountM,Meter.next,Meter.localOp,unitOp]
  split
  case isFalse bad =>
    apply (count_zero_iff cs).mpr
    rintro ⟨p,hp⟩
    exact bad ((Atlas.denseM_iff o D cs).mpr ⟨p,h p hp,hp⟩)
  rename_i ok
  obtain ⟨p,e,hp⟩ := (Atlas.denseM_iff o D cs).mp ok
  have cover (q : Fin n → V) (hq : Realizes cs q) : Proper q p ∨ Proper q (-p) :=
    Atlas.proper_or_neg fun i j => (h q hq i j).trans (e i j).symm
  split
  · rename_i yes
    obtain ⟨sep,hn⟩ := (secondM_iff o D cs hp e).mp yes
    refine (count_exact _ _).mpr ⟨![p,-p],?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact hp
      exact hn
    · intro i j pr
      fin_cases i <;> fin_cases j
      · rfl
      · exact (sep pr).elim
      · exact (sep ((values_iff _ _).mp ((values_iff _ _).mpr pr).symm)).elim
      rfl
    intro q hq
    rcases cover q hq with pos|neg
    · exact ⟨0,pos⟩
    exact ⟨1,neg⟩
  rename_i no
  refine (count_exact _ _).mpr ⟨fun _ => p,fun _ => hp,fun i j _ => Subsingleton.elim i j,?_⟩
  intro q hq
  refine ⟨0,?_⟩
  rcases cover q hq with pos|neg
  · exact pos
  have eq : Proper p (-p) := by
    by_contra sep
    exact no ((secondM_iff o D cs hp e).mpr ⟨sep,(Axis.transport_pose neg cs).mp hq⟩)
  exact (values_iff _ _).mp (((values_iff _ _).mpr neg).trans ((values_iff _ _).mpr eq).symm)

assert_kernel_only secondM_iff
assert_kernel_only denseCountM_steps
assert_kernel_only denseCountM_spec
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
