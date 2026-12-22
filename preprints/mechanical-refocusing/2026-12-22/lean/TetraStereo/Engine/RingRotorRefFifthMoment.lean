import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFifthScale

/-!
# Recovering the active pairs and the entire nonlinear force from two local moments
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

namespace PairTests

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem moment [DecidableEq ι] (I : Finset ι) (a : ι → ℝ)
    (z : Y) (hx : J i x = z) (hy : J i y = z)
    (ho : ∀ j, j ≠ i → J j x = 0 ∨ J j y = 0) (n : ℕ) :
    ∑ j ∈ I, a j * (‖J j x‖^n * ⟪J j x,J j y⟫_ℝ) =
      (if i ∈ I then a i else 0) * (‖z‖^n * ‖z‖^2) := by
  have hv (j : ι) (hn : j ≠ i) : a j * (‖J j x‖^n * ⟪J j x,J j y⟫_ℝ) = 0 := by
    rcases ho j hn with p|p <;> simp [p]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem i h (fun j _ hn => hv j hn),
      hx,hy,real_inner_self_eq_norm_sq]
  next h =>
    rw [zero_mul]
    exact Finset.sum_eq_zero fun j hj => hv j (fun p => h (p ▸ hj))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem coefficients [DecidableEq ι] [Nontrivial Y]
    (p : PairTests J) {a b : ι → ℝ} {m : ℕ}
    (eq : ∀ x y, ∑ j ∈ I, a j * (‖J j x‖^m * ⟪J j x,J j y⟫_ℝ) =
      ∑ j ∈ I', b j * (‖J j x‖^m * ⟪J j x,J j y⟫_ℝ)) (i : ι) :
    (if i ∈ I then a i else 0) = (if i ∈ I' then b i else 0) := by
  obtain ⟨z,hz⟩ := exists_ne (0:Y)
  obtain ⟨x,y,hx,hy,ho⟩ := p i z
  have h := eq x y
  rw [moment I a z hx hy ho,moment I' b z hx hy ho] at h
  exact mul_right_cancel₀ (by positivity : ‖z‖^m * ‖z‖^2 ≠ 0) h

theorem two_orders [Nontrivial Y] (p : PairTests J)
    (he : ∀ i, (e i).J = J i) (hf : ∀ i, (f' i).J = J i)
    (h3 : ∀ x, cubicPart I e 0 x = cubicPart I' f' 0 x)
    (h5 : ∀ x, quintic I e 0 x = quintic I' f' 0 x) :
    SameActive I I' e f' := by
  classical
  have h₁ := p.coefficients (I := I) (I' := I') (m := 2)
    (a := fun j => (e j).thirdWeight) (b := fun j => (f' j).thirdWeight) (by
      intro x y
      simpa only [cubicPart,sum_inner,Bond.paired_three,he,hf] using
        congrArg (fun z => ⟪z,y⟫_ℝ) (h3 x))
  have h₂ := p.coefficients (I := I) (I' := I') (m := 4)
    (a := fun j => (e j).fifthWeight) (b := fun j => (f' j).fifthWeight) (by
      intro x y
      simpa only [quintic,sum_inner,Bond.paired_five,he,hf] using
        congrArg (fun z => ⟪z,y⟫_ℝ) (h5 x))
  have hi : I = I' := by
    ext j
    have eq := h₁ j
    have ha := (e j).thirdWeight_pos.ne'
    have hb := (f' j).thirdWeight_pos.ne'
    split_ifs at eq <;> tauto
  subst I'
  refine ⟨rfl,fun j hj => Bond.weight_pair ?_ ?_⟩
  · simpa only [if_pos hj] using h₁ j
  · simpa only [if_pos hj] using h₂ j

end PairTests

assert_kernel_only PairTests.moment
assert_kernel_only PairTests.coefficients
assert_kernel_only PairTests.two_orders

end TetraStereo.Engine.RingSaddle.Passage
end
