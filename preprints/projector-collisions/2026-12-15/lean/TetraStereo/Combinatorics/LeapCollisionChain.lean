import TetraStereo.Combinatorics.LeapCollisionLocal

namespace TetraStereo.Combinatorics.Universal.Collision
open Filter Topology
open scoped InnerProductSpace
noncomputable section

/-! Linearization of the six actual measurements on each embedded
triene. Each of the four signed carriers per site can have its own
strict lower bound on the normalized signed projection. -/

namespace Triene
open Patch.Fiber.Conic.Triple

variable {n : ℕ}

abbrev Normals (n : ℕ) := Pose (Fin n) 3
abbrev Observations (n : ℕ) := Fin n → Fin 6 → ℝ
abbrev Thresholds (n : ℕ) := Fin n → Fin 3 → Fin 4 → ℝ

def sensor (k : Fin n) : Fin 6 → Axis 3 :=
  Fin.append (fun i : Fin 3 => Chain.point (Chain.probe k i).b - Chain.point (Chain.probe k i).a)
    (fun i : Fin 3 => (Chain.probe k i).normals .E Chain.point 0)

def table (p : Normals n) : Observations n := fun k => Chain.observed k (p k)

theorem entry (p : Normals n) (k : Fin n) (r : Fin 6) :
    table p k r = ⟪p k,sensor k r⟫_ℝ^2 / ‖sensor k r‖^2 := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ r
  · intro i
    rw [table,Chain.observed,sensor,Fin.append_left,Fin.append_left,real_inner_comm]
  intro i
  rw [table,Chain.observed,sensor,Fin.append_right,Fin.append_right]

def sumRow (k : Fin n) (u : Axis 3) : Grid (Fin n) 3 →ₗ[ℝ] ℝ where
  toFun z := (∑ i, ∑ j, u i * u j * z k i j) / ‖u‖^2
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]
  map_smul' c x := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,← mul_div_assoc]
    congr 1
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

def linear (n : ℕ) : Grid (Fin n) 3 →L[ℝ] Observations n :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun r =>
    (sumRow k (sensor k r)).toContinuousLinearMap

theorem table_eq (p : Normals n) : linear n (projector p) = table p := by
  funext k r
  rw [entry]
  change ((∑ i, ∑ j, sensor k r i * sensor k r j * (p k i * p k j)) /
    ‖sensor k r‖^2) = _
  simp only [PiLp.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

def margin (u : Thresholds n) (p : Normals n) := ∀ k i j,
  u k i j < ⟪p k,(Chain.probe k i).normals .E Chain.point j⟫_ℝ /
    ‖(Chain.probe k i).normals .E Chain.point j‖

theorem margin_neighborhood {u : Thresholds n} {p : Normals n} (h : margin u p) :
    {q | margin u q} ∈ 𝓝 p := by
  change ∀ᶠ q in 𝓝 p, margin u q
  unfold margin
  refine eventually_all.mpr (fun k => eventually_all.mpr
    (fun i => eventually_all.mpr (fun j => ?_)))
  exact continuousAt_const.eventually_lt
    (((continuous_apply k).inner continuous_const).div_const _).continuousAt (h k i j)

theorem positive_iff (p : Normals n) : margin 0 p ↔
    ∀ k i j, 0 < ⟪p k,(Chain.probe k i).normals .E Chain.point j⟫_ℝ := by
  simp only [margin,Pi.zero_apply,Chain.ray_normalized_positive,Chain.ray_positive]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def process (c : Y) (L : Observations n →L[ℝ] Y) : Reading (Fin n) 3 Y :=
  ⟨c,L.comp (linear n)⟩

theorem processed (c : Y) (L : Observations n →L[ℝ] Y) :
    (process c L).observe = (fun p => c + L (table p)) := by
  funext p
  simp only [process,Reading.observe,ContinuousLinearMap.comp_apply,table_eq]

theorem signed_collision (c : Y) (L : Observations n →L[ℝ] Y) {p v : Normals n}
    (hp : Units p) (ht : Tangent p v) (hv : v ≠ 0)
    (hz : fderiv ℝ (fun q => c + L (table q)) p v = 0)
    {u : Thresholds n} (hu : margin u p) {U : Set (Normals n)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      curve p v t ∈ U ∧ curve p v (-t) ∈ U ∧
      margin u (curve p v t) ∧ margin u (curve p v (-t)) ∧
      Units (curve p v t) ∧ Units (curve p v (-t)) ∧
      curve p v t ≠ curve p v (-t) ∧
      projector (curve p v t) ≠ projector (curve p v (-t)) ∧
      c + L (table (curve p v t)) = c + L (table (curve p v (-t))) := by
  rw [← processed] at hz
  have h := (process c L).collision hp ht hv hz (inter_mem hU (margin_neighborhood hu))
  rw [processed] at h
  filter_upwards [h] with t h'
  exact ⟨h'.1.1,h'.2.1.1,h'.1.2,h'.2.1.2,h'.2.2⟩

end Triene
assert_kernel_only Triene.processed
assert_kernel_only Triene.positive_iff
assert_kernel_only Triene.signed_collision

end
end TetraStereo.Combinatorics.Universal.Collision
