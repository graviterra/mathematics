import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReach

/-!
# Choosing a return derivative that removes a kernel direction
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


/-- A direction missed by all previous returns detects a new one by reciprocity. -/
theorem Spans.new_column {hc : Complete F} (hs : Spans hc h R x)
    (hd : ContDiff ℝ 1 F) (hu : Work F U) (hA : A.range ≠ ⊤) :
    ∃ p v : X, verticalBlock hc h (rev (hc.atTime h (x,p))) v ∉ A.range ∧
      ∀ᶠ z in 𝓝 (rev (hc.atTime h (x,p))), R z.1 (hc.atTime h z).1 := by
  have hne : A.rangeᗮ ≠ ⊥ := fun e => hA (Submodule.orthogonal_eq_bot_iff.mp e)
  obtain ⟨d,hd',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p,hp,hopen⟩ := hs d hne
  let v := verticalBlock hc h (x,p) d
  refine ⟨p,v,fun hv => hp ?_,hopen⟩
  have he := (Submodule.mem_orthogonal _ _).mp hd' _ hv
  rw [reciprocity hc hd hu] at he
  exact inner_self_eq_zero.mp he

/-- A rank-one update puts this column on the chosen kernel vector. -/
theorem raise_column (hA : A.range ≠ ⊤) (hd : d ∉ A.range) :
    ∃ l : X →L[ℝ] ℝ, (A + l.smulRight d).ker < A.ker := by
  have hk : A.ker ≠ ⊥ := by
    intro h
    exact hA (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp h)))
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let l : X →L[ℝ] ℝ := innerSL ℝ u
  have hl : l u ≠ 0 := fun e => hn (inner_self_eq_zero.mp e)
  refine ⟨l,?_,?_⟩
  · intro w hw
    change A w + l w • d = 0 at hw
    by_cases h : l w = 0
    · simpa [h] using hw
    · have hz : l w • d ∈ A.range := by
        rw [eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hw : l w • d + A w = 0)]
        exact A.range.neg_mem ⟨w,rfl⟩
      exact (hd ((Submodule.smul_mem_iff _ h).mp hz)).elim
  · intro h
    have hw := h hu
    change A u + l u • d = 0 at hw
    rw [show A u = 0 from hu,zero_add] at hw
    have he := (smul_eq_zero.mp hw).resolve_left hl
    exact hd (by rw [he]; exact A.range.zero_mem)

assert_kernel_only Spans.new_column
assert_kernel_only raise_column

end TetraStereo.Engine.RingSaddle.Passage
end
