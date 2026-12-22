import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeRange

/-!
# The entire complementary motion is identified

Deleting the common resonant coordinates of a competing trajectory
leaves an exact trajectory of the reference force. No smoothness,
completeness or uniqueness of the competitor is required.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

variable [FiniteDimensional ℝ X] {p u : ℝ → X} {W : Submodule ℝ X}

/-- Orthogonal component outside W, still expressed in ambient coordinates. -/
def outside (W : Submodule ℝ X) := ContinuousLinearMap.id ℝ X - W.starProjection

theorem outside_apply (x : X) : outside W x = x - W.starProjection x := rfl

theorem outside_zero : outside W d = 0 ↔ d ∈ W := by
  rw [outside_apply,sub_eq_zero,eq_comm,Submodule.starProjection_eq_self_iff]

theorem outside_eq {x y : X} : outside W x = outside W y ↔ x-y ∈ W := by
  rw [← sub_eq_zero,← map_sub,outside_zero]

theorem Split.project_force (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0) (x : X) :
    (quiet A T L).starProjection (F x) = A ((quiet A T L).starProjection x) := by
  let P := quiet A T L
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (quiet_invariant _ (P.starProjection_apply_mem x))
  intro z hz
  have e : ⟪A (P.starProjection x),z⟫_ℝ = ⟪P.starProjection x,A z⟫_ℝ :=
    r.symm _ _
  rw [inner_sub_left,real_inner_comm z (F x),r.project z (quiet_dark hl hn hz),
    e,real_inner_comm x (A z),← inner_sub_left]
  exact Submodule.starProjection_inner_eq_zero x _ (quiet_invariant z hz)

theorem Split.outside_force (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hg : ∀ x, F x - G x ∈ quiet A T L) (x : X) :
    outside (quiet A T L) (G x) = F (outside (quiet A T L) x) := by
  let P := quiet A T L
  have hd := quiet_dark hl hn (P.starProjection_apply_mem x)
  rw [← outside_eq.mpr (hg x),outside_apply,r.project_force hl hn,outside_apply,
    sub_eq_add_neg x,r.shift _ (by rw [map_neg,hd,neg_zero]),map_neg,sub_eq_add_neg]

theorem Split.outside_motion (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hg : ∀ x, F x - G x ∈ quiet A T L) (m : Motion G q v) :
    Motion F (outside (quiet A T L) ∘ q) (outside (quiet A T L) ∘ v) := by
  let P := outside (quiet A T L)
  refine ⟨fun t => P.hasFDerivAt.comp_hasDerivAt t (m.position t),fun t => ?_⟩
  rw [Function.comp_apply,← r.outside_force hl hn hg]
  exact P.hasFDerivAt.comp_hasDerivAt t (m.velocity t)

/-- At *all* times the two trajectories may differ only within the
common resonant space. The two launches need only agree outside it. -/
theorem Split.same_outside (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hg : ∀ x, F x - G x ∈ quiet A T L) (m : Motion F q v) (n : Motion G p u)
    (hx : q 0 - p 0 ∈ quiet A T L) (hy : v 0 - u 0 ∈ quiet A T L) (t : ℝ) :
    q t - p t ∈ quiet A T L ∧ v t - u t ∈ quiet A T L := by
  have mx := r.outside_motion hl hn (fun x => by simp) m
  have my := r.outside_motion hl hn hg n
  have eq := mx.unique r.regular my (outside_eq.mpr hx) (outside_eq.mpr hy) t
  exact ⟨outside_eq.mp eq.1,outside_eq.mp eq.2⟩

theorem Split.hidden_motion (r : Split F U A T) (hl : h ∈ closure L) (hn : h ≠ 0)
    (hv : Work G V) (he : observation F L = observation G M) (m : Motion F q v)
    (n : Motion G p u) (hx : q 0 = p 0) (hy : v 0 = u 0) (t : ℝ) :
    q t - p t ∈ quiet A T (closure L) ∧ v t - u t ∈ quiet A T (closure L) :=
  r.same_outside hl hn (r.hidden hv he) m n (by simp [hx]) (by simp [hy]) t

assert_kernel_only outside_apply
assert_kernel_only outside_zero
assert_kernel_only outside_eq
assert_kernel_only Split.project_force
assert_kernel_only Split.outside_force
assert_kernel_only Split.outside_motion
assert_kernel_only Split.same_outside
assert_kernel_only Split.hidden_motion

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
