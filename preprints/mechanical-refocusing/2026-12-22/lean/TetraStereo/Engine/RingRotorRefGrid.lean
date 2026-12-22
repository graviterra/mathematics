import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSigns

/-!
# Finite signed projection values from arbitrary unlabelled pooling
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


/-- The orbit allowed by all resonant coordinate sign flips.
No independence of the signs is presumed. -/
def flips (W : Submodule ℝ X) (x : X) {m : ℕ} (E : OrthonormalBasis (Fin m) ℝ W)
    (d : W) (j : Fin m → Bool) : ℝ :=
  ∑ i, ⟪E i,d⟫_ℝ * (if j i then ⟪(E i : X),x⟫_ℝ else -⟪(E i : X),x⟫_ℝ)

def SignMatch (W : Submodule ℝ X) {m : ℕ} (E : OrthonormalBasis (Fin m) ℝ W)
    (x y : X) := ∀ i, ⟪(E i : X),y⟫_ℝ = ⟪(E i : X),x⟫_ℝ ∨
      ⟪(E i : X),y⟫_ℝ = -⟪(E i : X),x⟫_ℝ

omit [FiniteDimensional ℝ X] in
theorem signed_grid {W : Submodule ℝ X} {m : ℕ} (E : OrthonormalBasis (Fin m) ℝ W)
    (hs : SignMatch W E x y) (d : W) :
    ⟪(d : X),y⟫_ℝ ∈ Set.range (flips W x E d) := by
  classical
  let j := fun i => decide (⟪(E i : X),y⟫_ℝ = ⟪(E i : X),x⟫_ℝ)
  have he : ∑ i, ⟪E i,d⟫_ℝ • (E i : X) = (d : X) := by
    simpa only [map_sum,map_smul] using congrArg W.subtype (E.sum_repr' d)
  refine ⟨j,?_⟩
  rw [← he,sum_inner,flips]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left]
  congr 1
  simp only [j,decide_eq_true_eq]
  split
  · exact Eq.symm ‹_›
  · exact ((hs i).resolve_left ‹_›).symm

theorem signed_frame (r : Split F U A T) (hl : h ∈ closure L) (hn : h ≠ 0) :
    ∃ (m : ℕ) (E : OrthonormalBasis (Fin m) ℝ (quiet A T (closure L))),
      ∀ x y, Edge (limit (travel F L)) x y → SignMatch _ E x y := by
  obtain ⟨m,E,k,res⟩ := quiet_basis r.symm hl hn T
  refine ⟨m,E,fun x y he i => ?_⟩
  exact Axis.signs (r.axis _ _ (res i)) (fun t ht => (res i).times t (subset_closure ht)) he

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem finite_locally {S : Set ℝ} (hs : S.Finite) {g : X → ℝ} (hg : ContinuousAt g p)
    (im : ∀ᶠ a in 𝓝 p, g a ∈ S) : ∀ᶠ a in 𝓝 p, g a = g p := by
  have ho : (S \ {g p})ᶜ ∈ 𝓝 (g p) :=
    (hs.diff.isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [im,hg.eventually ho] with a h₁ h₂
  by_contra h
  exact h₂ ⟨h₁,h⟩

assert_kernel_only signed_grid
assert_kernel_only signed_frame
assert_kernel_only finite_locally

end TetraStereo.Engine.RingSaddle.Passage
end
