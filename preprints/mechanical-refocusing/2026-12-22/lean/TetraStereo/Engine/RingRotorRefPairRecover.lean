import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPairScale

/-!
# Exactly which positive-rest edge data occur in the nonlinear remainder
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


def SameActive (I I' : Finset ι) (e f' : ι → Bond X Y) :=
  I = I' ∧ ∀ i ∈ I, (e i).a = (f' i).a ∧ (e i).k*(e i).rest = (f' i).k*(f' i).rest

theorem PairTests.recovers [Nontrivial Y] (p : PairTests J)
    (he : ∀ i, (e i).J = J i) (hf : ∀ i, (f' i).J = J i) :
    tailForce I e H = tailForce I' f' P ↔ SameActive I I' e f' := by
  classical
  constructor
  · intro h
    have hv (j : ι) (z : Y) :
        (if j ∈ I then value (e j) z else 0) =
        (if j ∈ I' then value (f' j) z else 0) := by
      obtain ⟨u,v,hu,hv,ho⟩ := p j z
      rw [← pair_read I e he H z hu hv ho,← pair_read I' f' hf P z hu hv ho,h]
    have hi : I = I' := by
      ext j
      obtain ⟨z,hz⟩ := exists_ne (0:Y)
      have eq := hv j z
      have ha := (value_positive (e j) z hz).ne'
      have hb := (value_positive (f' j) z hz).ne'
      split_ifs at eq <;> tauto
    subst I'
    refine ⟨rfl,fun j hj => amplitude fun z => ?_⟩
    simpa only [if_pos hj] using hv j z
  · rintro ⟨rfl,hq⟩
    funext x
    apply ext_inner_right ℝ
    intro y
    rw [tailForce_sum,tailForce_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Bond.r,Bond.r,(hq j hj).1,(hq j hj).2,he,hf]

assert_kernel_only PairTests.recovers

end TetraStereo.Engine.RingSaddle.Passage
end
