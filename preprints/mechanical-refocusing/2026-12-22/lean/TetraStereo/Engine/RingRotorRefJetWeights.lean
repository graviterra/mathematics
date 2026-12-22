import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFifthMoment

/-!
# Two local nonlinear force coefficients identify every active interaction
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

theorem moment_perp (I : Finset ι) (e : ι → Bond X Y)
    (hd : detector I e d = 0) (x : X) :
    ⟪cubicPart I e 0 x,d⟫_ℝ = 0 ∧ ⟪quintic I e 0 x,d⟫_ℝ = 0 := by
  have hz := (detector_iff I e).mp hd
  simp only [cubicPart,quintic,sum_inner,Bond.paired_three,Bond.paired_five]
  constructor <;> apply Finset.sum_eq_zero <;> intro i hi <;> simp [hz i hi]

theorem PairTests.hidden_moments [Nontrivial Y] (p : PairTests J)
    (he : ∀ i, (e i).J = J i) (hf : ∀ i, (f' i).J = J i)
    (hw : ∀ d ∈ W, detector I e d = 0 ∧ detector I' f' d = 0)
    (h₃ : ∀ x, cubicPart I e 0 x - cubicPart I' f' 0 x ∈ W)
    (h₅ : ∀ x, quintic I e 0 x - quintic I' f' 0 x ∈ W) :
    SameActive I I' e f' := by
  apply p.two_orders he hf
  · intro x
    obtain ⟨ha,hb⟩ := hw _ (h₃ x)
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,(moment_perp I e ha x).1,(moment_perp I' f' hb x).1,sub_zero]
  · intro x
    obtain ⟨ha,hb⟩ := hw _ (h₅ x)
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,(moment_perp I e ha x).2,(moment_perp I' f' hb x).2,sub_zero]

theorem SameActive.linearization
    (he : ∀ i, (e i).J = J i) (hf : ∀ i, (f' i).J = J i)
    (ha : SameActive I I' e f') (H P : X →L[ℝ] X) (x : X) :
    nearMatrix I e H x - nearMatrix I' f' P x =
      (H + detector I e) x - (P + detector I' f') x := by
  rcases ha with ⟨rfl,hq⟩
  simp only [nearMatrix,detector,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,Bond.near,Finset.sum_add_distrib]
  have h (i : ι) (hi : i ∈ I) :
      ((e i).k*(e i).rest/(e i).a) • (e i).J.adjoint ((e i).J x) =
      ((f' i).k*(f' i).rest/(f' i).a) • (f' i).J.adjoint ((f' i).J x) := by
    rw [he,hf,(hq i hi).1,(hq i hi).2]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    Finset.sum_congr rfl h]
  abel

assert_kernel_only moment_perp
assert_kernel_only PairTests.hidden_moments
assert_kernel_only SameActive.linearization

end TetraStereo.Engine.RingSaddle.Passage
end
