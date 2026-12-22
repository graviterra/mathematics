import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFifth

/-!
# Two weights resolve each smoothed pair
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {P : X →L[ℝ] X}

variable {j : ℕ} {s : ℝ} {S : X →L[ℝ] X}
    {N : ℝ → X → X} {W : Submodule ℝ X}

namespace Bond

def thirdWeight (b : Bond X Y) := b.k*b.rest/(2*b.a^3)
def fifthWeight (b : Bond X Y) := (3/(4*b.a^2))*b.thirdWeight

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem thirdWeight_pos (b : Bond X Y) : 0 < b.thirdWeight := by
  have hk := b.hk
  have hr := b.hr
  have ha := b.ha
  unfold thirdWeight
  positivity

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem weight_pair {b c : Bond X Y} (h : b.thirdWeight = c.thirdWeight)
    (k : b.fifthWeight = c.fifthWeight) :
    b.a = c.a ∧ b.k*b.rest = c.k*c.rest := by
  rw [fifthWeight,fifthWeight,h] at k
  have he := mul_right_cancel₀ c.thirdWeight_pos.ne' k
  have hb := b.ha
  have hc := c.ha
  field_simp at he
  have e : b.a = c.a := (sq_eq_sq₀ hb.le hc.le).mp (by linarith)
  rw [thirdWeight,thirdWeight,e] at h
  exact ⟨e,(div_left_inj' (by positivity : (2:ℝ)*c.a^3 ≠ 0)).mp h⟩

theorem paired_three (b : Bond X Y) (x y : X) :
    ⟪b.remainder 0 x,y⟫_ℝ =
    b.thirdWeight * (‖b.J x‖^2 * ⟪b.J x,b.J y⟫_ℝ) := by
  have ha := b.ha
  simp only [remainder,zero_smul,b.r_zero,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,thirdWeight]
  field_simp
  ring

theorem paired_five (b : Bond X Y) (x y : X) :
    ⟪b.fifth 0 x,y⟫_ℝ =
    b.fifthWeight * (‖b.J x‖^4 * ⟪b.J x,b.J y⟫_ℝ) := by
  have ha := b.ha
  simp only [fifth,zero_smul,b.r_zero,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,thirdWeight,fifthWeight]
  field_simp
  ring

end Bond

def quintic (I : Finset ι) (e : ι → Bond X Y) (s : ℝ) (x : X) :=
  ∑ i ∈ I, (e i).fifth s x

theorem fifth_continuous (I : Finset ι) (e : ι → Bond X Y) (x : X) :
    Continuous fun s => quintic I e s x :=
  continuous_finset_sum I (fun i _ => (e i).fifth_cont x)

theorem fifth_expansion (I : Finset ι) (e : ι → Bond X Y) (s : ℝ) (x : X) :
    cubicPart I e s x = cubicPart I e 0 x - (s^2) • quintic I e s x := by
  unfold cubicPart quintic
  rw [Finset.smul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (e i).rem_fifth s x

assert_kernel_only Bond.thirdWeight_pos
assert_kernel_only Bond.weight_pair
assert_kernel_only Bond.paired_three
assert_kernel_only Bond.paired_five
assert_kernel_only fifth_continuous
assert_kernel_only fifth_expansion

end TetraStereo.Engine.RingSaddle.Passage
end
