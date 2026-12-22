import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderPointParity
import TetraStereo.Engine.RingRotorRefCyclesGrowth
import TetraStereo.Engine.RingRotorRefDeltaModes
import TetraStereo.Engine.RingRotorRefTransferMinimum

/-! # A rough rival separates on a single reversing line -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real Endpoint Refocus
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {F G : X → X} {U V : X → ℝ} {d : X} {L M : Set ℝ} {k h : ℝ}
    {A T : X →L[ℝ] X}

def component (G : X → X) (d : X) (x : ℝ) := ⟪d,G (x • d)⟫_ℝ
def potential (V : X → ℝ) (d : X) (x : ℝ) := V (x • d) - V 0

theorem component_work (hv : Work G V) (d : X) :
    Work (component G d) (potential V d) := by
  intro x
  let e := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  have he : HasFDerivAt (fun s : ℝ => s • d) e x := e.hasFDerivAt
  convert ((hv (x • d)).comp x he).sub_const (V 0) using 1
  apply ContinuousLinearMap.ext
  intro y
  change ⟪-component G d x,y⟫_ℝ = ⟪-G (x • d),y • d⟫_ℝ
  rw [component,inner_neg_left,inner_neg_left,real_inner_smul_right,real_inner_comm d]
  rfl

theorem linear_axis (u : Axis F d k) (h₀ : F 0 = 0) (x : ℝ) :
    F (x • d) = (-(k^2)*x) • d := by
  simpa only [zero_add,h₀,zero_sub,neg_mul,neg_smul] using u.shift 0 x

variable [FiniteDimensional ℝ X]

theorem separates (r : Split F U A T) (h₀ : F 0 = 0)
    (u : Resonance A T L d k) (hf : changesSign L k)
    (line : resonantSpace A T L ≤ Submodule.span ℝ {d})
    (hv : Work G V) (he : observation F L = observation G M) :
    (∀ s : ℝ, G (s • d) = component G d s • d) ∧
    ∀ x, ⟪d,G x⟫_ℝ = component G d ⟪d,x⟫_ℝ := by
  obtain ⟨t,ht,hf⟩ := hf
  have hn : t ≠ 0 := by intro e; norm_num [e] at hf
  have ax := r.axis _ _ u
  constructor
  · intro s
    have sub := line (r.hidden_resonant ht hn hv he (s • d))
    have f : F (s • d) ∈ Submodule.span ℝ {d} := by
      rw [linear_axis ax h₀]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
    have g := (Submodule.span ℝ {d}).sub_mem f sub
    rw [sub_sub_cancel] at g
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp g
    rw [component,← ha,real_inner_smul_right,u.unit,mul_one]
  · intro x
    let z := ⟪d,x⟫_ℝ • d
    have hz : ⟪d,z⟫_ℝ = ⟪d,x⟫_ℝ := by
      unfold z
      rw [real_inner_smul_right,u.unit,mul_one]
    have orth : x-z ∈ (resonantSpace A T L)ᗮ := by
      intro y hy
      obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (line hy)
      rw [← hb,real_inner_smul_left,inner_sub_right,hz,sub_self,mul_zero]
    have e := r.hidden_outside ht hn hv he orth z
    rw [add_sub_cancel] at e
    have eq := congrArg (fun y => ⟪d,y⟫_ℝ) e
    simp only [Pi.sub_apply,inner_sub_right,ax.project,hz] at eq
    change ⟪d,G x⟫_ℝ = ⟪d,G z⟫_ℝ
    linarith only [eq]

assert_kernel_only component_work
assert_kernel_only linear_axis
assert_kernel_only separates
end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
