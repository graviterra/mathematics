import TetraStereo.Combinatorics.UniversalMolJointForce
import TetraStereo.Combinatorics.UniversalMolJointIndexMeter
import TetraStereo.Combinatorics.UniversalAtlasAvailable
import Mathlib.Algebra.BigOperators.Fin

/-!
# From stereochemical constraints to an indexed partial distance table

Every populated entry agrees with every feasible pose. The adaptive
row test can therefore certify all missing squared distances. This
is a uniqueness implication and does not establish feasibility.

There are n² ordered pairs and m constraint rows. The full cache costs
O(n²(m+1) + m²) arithmetic RAM steps. A single angle row can trigger
its two side lookups on at most two ordered pairs in the entire grid.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open HexagonStrip HexagonCage.Runtime DistanceRows

variable {n : ℕ} (cs : List (Constraint (Fin n)))

def observedM : Meter (Atlas.Observations (Fin n)) :=
  cache fun i => cache fun j => forceM cs i j

theorem observedM_out : (observedM cs).out = fun i j => (forceM cs i j).out := by
  simp only [observedM,cache_out]

theorem observedM_sound (p : Fin n → V) (hp : Realizes cs p)
    (i j : Fin n) (r : ℚ) (h : (observedM cs).out i j = some r) :
    ‖p i-p j‖^2 = (r : ℝ) := by
  rw [observedM_out] at h
  exact forceM_sound cs i j p hp r h

theorem observedM_rev (i j : Fin n) : (observedM cs).out i j = (observedM cs).out j i := by
  rw [observedM_out]
  exact forceM_rev cs i j

@[simp] theorem observedM_self (i : Fin n) : (observedM cs).out i i = some 0 := by
  rw [observedM_out]
  exact forceM_self cs i

theorem observedM_perm {ds : List (Constraint (Fin n))} (h : cs.Perm ds) :
    (observedM cs).out = (observedM ds).out := by
  rw [observedM_out,observedM_out]
  exact funext fun i => funext fun j => forceM_perm cs i j h

theorem observedM_rebuild (o : Fin n) (ok : (Atlas.availableM o (observedM cs).out).out = true)
    (p : Fin n → V) (hp : Realizes cs p) :
    Atlas.liftQ (Atlas.rebuild (List.finRange n) o (Atlas.zeroFill (observedM cs).out)) =
      fun i j => ‖p i-p j‖^2 :=
  Atlas.available_forces ok ⟨p,fun _ _ => rfl,hp.1⟩ (observedM_sound cs p hp)

private theorem fin_cells (f : Fin n → ℕ) :
    cells (List.finRange n) f = n + 1 + ∑ i, f i := by
  rw [cells,← Fin.sum_univ_def]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  omega

theorem observedM_exact :
    (observedM cs).steps = (n+1)^2 + ∑ i, ∑ j, forceCost cs i j := by
  simp only [observedM,cache,forceM_steps,fin_cells,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

private def charge (m : ℕ) (a b i j : Fin n) :=
  if i = a then if j = b then 4*m+4 else 0 else 0

private theorem charge_total (m : ℕ) (a b : Fin n) :
    ∑ i, ∑ j, charge m a b i j = 4*m+4 := by
  have row (i : Fin n) : ∑ j, charge m a b i j = if i = a then 4*m+4 else 0 := by
    by_cases h : i = a <;> simp [charge,h]
  simp [row]

private theorem charge_bound (m : ℕ) (a b : Fin n) (c : Constraint (Fin n))
    (miss : ∀ i j, ¬ pair i j a b → angleCost m i j c = 1) :
    ∑ i, ∑ j, (angleCost m i j c + 1) ≤ 2*n^2 + 2*(4*m+4) := by
  have bound (i j : Fin n) : angleCost m i j c + 1 ≤
      2 + charge m a b i j + charge m b a i j := by
    by_cases hit : pair i j a b
    · have le := angleCost_bound m i j c
      rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [show charge m i j i j = 4*m+4 by simp [charge]]
        omega
      rw [show charge m i j i j = 4*m+4 by simp [charge]]
      omega
    rw [miss i j hit]
    omega
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => bound i j).trans ?_
  simp only [Finset.sum_add_distrib,charge_total,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

private theorem angle_total (m : ℕ) (c : Constraint (Fin n)) :
    ∑ i, ∑ j, (angleCost m i j c + 1) ≤ 2*n^2 + 2*(4*m+4) := by
  cases c with
  | dot a x b d | bend a x b d =>
    exact charge_bound m a b _ (fun i j h => by simp [angleCost,h])
  | bond a b _ | nonbond a b _ | hand a b _ _ _ | alkene a b _ _ _ | disjoint a b _ _ =>
    exact charge_bound m a b _ (fun _ _ _ => rfl)

private theorem all_angles (m : ℕ) :
    ∑ i, ∑ j, cells cs (angleCost m i j) ≤ n^2 + cs.length*(2*n^2 + 2*(4*m+4)) := by
  induction cs with
  | nil =>
    simp [cells,sq]
  | cons c cs ih =>
    have step (i j : Fin n) :
        cells (c::cs) (angleCost m i j) =
          cells cs (angleCost m i j) + (angleCost m i j c + 1) := by
      simp only [cells,List.map_cons,List.sum_cons]
      omega
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    convert Nat.add_le_add ih (angle_total m c) using 1
    simp only [step,Finset.sum_add_distrib]

private theorem pair_work (i j : Fin n) :
    forceCost cs i j ≤ 2*cs.length + 2 + cells cs (angleCost cs.length i j) := by
  have side : sideCost cs.length i j ≤ 2*cs.length + 1 := by
    unfold sideCost loop
    split <;> omega
  unfold forceCost
  split
  · unfold cells
    omega
  omega

def observedCost (n m : ℕ) := (n+1)^2 + n^2*(4*m+3) + 2*m*(4*m+4)

theorem observedM_steps : (observedM cs).steps ≤ observedCost n cs.length := by
  rw [observedM_exact]
  have le := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pair_work cs i j
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at le
  refine (Nat.add_le_add_left (le.trans
    (Nat.add_le_add_left (all_angles cs cs.length) _)) _).trans ?_
  unfold observedCost
  exact le_of_eq (by ring)

assert_kernel_only observedM_out
assert_kernel_only observedM_sound
assert_kernel_only observedM_rev
assert_kernel_only observedM_self
assert_kernel_only observedM_perm
assert_kernel_only observedM_rebuild
assert_kernel_only observedM_exact
assert_kernel_only observedM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
