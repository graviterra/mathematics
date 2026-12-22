import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeSlope

/-!
# An exact norm for force discrepancies from four directional costs
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

variable {D : Set X} {B C : ℝ}

/-- Subtract the two observed directional differences. The same source
z is used for both. Only directions whose costs are under B are tested. -/
def Tests (S : Spectrum X) (D : Set X) (B C : ℝ) (V : X → ℝ) :=
  ∀ z ∈ D, ∀ x ∈ D, ∀ y ∈ D, link S B z x → link S B z y →
    ‖(bias S z y - bias S z x) - (V y - V x)‖ ≤ C * ‖y-x‖

theorem Work.minus (hu : Work F U) (hv : Work G V) :
    Work (F - G) (U - V) := by
  intro x
  have h := (hu x).sub (hv x)
  have e : -(F - G) x = -F x - -G x := by simp only [Pi.sub_apply]; abel
  rw [e,map_sub]
  exact h

omit [InnerProductSpace ℝ X] in
theorem Reversible.tests (hs : Reversible S U) :
    Tests S D B C V ↔ OnReturns S D B C (U-V) := by
  have hd {z x y : X} (p : link S B z x) (q : link S B z y) :
      (bias S z y - bias S z x) - (V y - V x) = (U - V) y - (U - V) x := by
    rw [bias,bias,hs.difference q.1,hs.difference p.1,Pi.sub_apply,Pi.sub_apply]
    ring
  constructor
  · intro h z hz x hx y hy p q
    rw [← hd p q]
    exact h z hz x hx y hy p q
  · intro h z hz x hx y hy p q
    rw [hd p q]
    exact h z hz x hx y hy p q


variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- An exact force error criterion on every open convex patch and at
every positive cap. The estimate uses no velocity, trajectory, elapsed
time, density or normalization on its left-hand side. -/
theorem force_norm (hl : Returns L) (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hu : Work F U) (hb : Confined U) (hg : Continuous G) (hv : Work G V)
    (ho : IsOpen D) (hd : Convex ℝ D) (hB : 0 < B) (hp : 0 ≤ C) :
    Tests (limit (travel F L)) D B C V ↔ ∀ x ∈ D, ‖F x - G x‖ ≤ C := by
  rw [(hu.limit L).tests]
  exact exact_bound hl hc hf hu hb (hf.continuous.sub hg) (hu.minus hv) ho hd hB hp

/-- The model V may simply be a linear trial potential. Testing
arbitrary small neighborhoods identifies the pointwise force error. -/
theorem force_at (hl : Returns L) (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hu : Work F U) (hb : Confined U) (hg : Continuous G) (hv : Work G V)
    (hB : 0 < B) (hp : 0 ≤ C) :
    ‖F x - G x‖ ≤ C ↔
      ∀ ε > C, ∃ r > (0:ℝ), Tests (limit (travel F L)) (Metric.ball x r) B ε V := by
  have hi (ε : ℝ) (he : C < ε) (r : ℝ) :=
    force_norm hl hc hf hu hb hg hv (Metric.isOpen_ball (x := x) (ε := r))
      (convex_ball x r) hB (hp.trans he.le)
  constructor
  · intro h ε he
    have hx := ((hf.continuous.sub hg).norm.continuousAt (x := x)).eventually
      (gt_mem_nhds (h.trans_lt he))
    obtain ⟨r,hr,hu'⟩ := Metric.eventually_nhds_iff.mp hx
    exact ⟨r,hr,(hi _ he _).mpr fun y hy => (hu' hy).le⟩
  · intro h
    refine le_of_forall_gt fun ε he => ?_
    obtain ⟨δ,hδ,hδε⟩ := exists_between he
    obtain ⟨r,hr,h⟩ := h δ hδ
    exact ((hi _ hδ _).mp h x (Metric.mem_ball_self hr)).trans_lt hδε


assert_kernel_only Work.minus
assert_kernel_only Reversible.tests
assert_kernel_only force_norm
assert_kernel_only force_at

end TetraStereo.Engine.RingSaddle.Passage
end
