import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessBase

/-! # The physical mass-weighted dictionary on a unit axis -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Multi
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

def injectAxis (y : Y) : (Ω → ℝ) →ₗ[ℝ] Pos Ω Y where
  toFun x := WithLp.toLp 2 fun v => x v • y
  map_add' x z := by ext; simp [add_smul]
  map_smul' x z := by ext; simp [smul_smul]

omit [DecidableEq ι] [Fintype ι] in
theorem edge_frame {y : Y} (hy : ‖y‖ = 1) :
    Frame (B.edge Y) B.vec (injectAxis y) (fun _ => y) := by
  refine ⟨fun _ => hy,?_,?_⟩
  · intro i x
    rw [B.edge_apply,B.dot_vec]
    simp [injectAxis,smul_smul,sub_smul]
  intro i
  ext j
  rw [B.entry]
  change _ = B.vec i j • y
  by_cases l : j = B.l i
  · subst j
    simp [B.left,vec,point,B.apart i]
  by_cases r : j = B.r i
  · subst j
    simp [B.right,vec,point,(B.apart i).symm]
  simp [vec,point,s,l,r]

assert_kernel_only injectAxis
assert_kernel_only edge_frame
end TetraStereo.Engine.RingSaddle.Passage.Network
end
