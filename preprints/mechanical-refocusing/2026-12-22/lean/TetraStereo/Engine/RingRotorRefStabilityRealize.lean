import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilitySystem
import TetraStereo.Engine.RingRotorRefTransportSpacing

/-! # Realizing atomic witnesses with a single fixed background -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Transport

variable {R B m ε : ℝ} {Q : Type} [Fintype Q] {q : Q → Row P} {d : ℕ}

namespace Realization
def radius (u : ℝ) := if 0 < u then (Real.sqrt u)⁻¹ else 1

theorem radius_pos (u : ℝ) : 0 < radius u := by
  unfold radius
  split <;> positivity

def mass (a : Atoms R) (u : ℝ) := if u ∈ a.s then a.f u else 1

theorem mass_pos (a : Atoms R) (u : ℝ) : 0 < mass a u := by
  unfold mass
  split
  · exact a.pos _ ‹_›
  · exact one_pos

/-- Set rest equal to the smoothing radius. Each atom then contributes
zero linearization, so the common linear term requires no retuning. -/
def atom (D : X →L[ℝ] Y) (a : Atoms R) (u : ℝ) : Bond X Y :=
  ⟨D,mass a u * radius u ^ 2,radius u,radius u,
    mul_pos (mass_pos a u) (pow_pos (radius_pos u) _),radius_pos u,radius_pos u⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem atom_weight (D : X →L[ℝ] Y) (a : Atoms R) (u : ℝ) (hu : u ∈ a.s) :
    weight (atom D a u) = a.f u := by
  have p := radius_pos u
  simp only [weight,atom,mass,if_pos hu]
  field_simp

theorem atom_near (D : X →L[ℝ] Y) (a : Atoms R) (u : ℝ) :
    (atom D a u).near = 0 := by
  have p := radius_pos u
  rw [Bond.near,Bond.linear,← add_smul]
  simp only [atom,mul_div_cancel_right₀ _ p.ne',neg_add_cancel,zero_smul]

theorem realize (hp : P.toLinearMap.IsSymmetric) (J : ι → X →L[ℝ] Y) (a : ι → Atoms R)
    (ha : ∀ i u, u ∈ (a i).s → 0 < u) :
    ∃ b : System P J R, b.base = P ∧ (∀ i, b.nodes i = (a i).s) ∧
      ∀ i g, (b.atoms i).val g = (a i).val g := by
  let s := fun i => (a i).s
  let e := fun i => atom (J i) (a i)
  have he : Valid J s e := by
    intro i u hu
    have p := ha i u hu
    refine ⟨rfl,?_⟩
    simp [e,atom,radius,p,inv_pow,Real.sq_sqrt p.le]
  have fixed : near s e P = P := by simp [near,nearMatrix,e,atom_near]
  let b : System P J R := ⟨s,e,P,he,hp,fixed,fun i u hu => ((a i).box u hu).2⟩
  refine ⟨b,rfl,fun _ => rfl,fun i g => ?_⟩
  apply Finset.sum_congr rfl
  intro u hu
  exact congrArg (· * g u) (atom_weight (J i) (a i) u hu)

end Realization

assert_kernel_only Realization.atom_weight
assert_kernel_only Realization.atom_near
assert_kernel_only Realization.realize
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
