import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStressRank

/-! # Projected edge vectors along isolated cycles and degree-two chains -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Refocus Module
open scoped InnerProductSpace

variable {X Y ι V Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y} {W : Submodule ℝ X}

namespace Incidence
variable {G : Incidence V J} {P : Rows Q J W} {active : Set ι} (B : G.Stars P active)

variable {c : ι → ℝ} {i j : ι}

/-- This operator sends a spatial direction to its projected edge vector. -/
def projected (J : ι → X →L[ℝ] Y) (W : Submodule ℝ X) (i : ι) : Y →L[ℝ] X :=
  Wᗮ.starProjection.comp (J i).adjoint

omit [Fintype ι] in
include B in
theorem Stars.nonzero [Nontrivial Y] (i : ι) : projected J W i ≠ 0 := by
  obtain ⟨z,hz⟩ := exists_ne (0:Y)
  obtain ⟨q,hq⟩ := B.seen i
  intro h
  have e : Wᗮ.starProjection ((J i).adjoint z) = 0 := DFunLike.congr_fun h z
  rw [Submodule.starProjection_apply_eq_zero_iff,Submodule.orthogonal_orthogonal] at e
  have k := P.kill q _ e
  rw [P.edge] at k
  exact (smul_ne_zero hq hz) k

/-- Only the two specified edges survive at a common vertex. -/
def Stars.Turn (i j : ι) : Prop :=
  i ≠ j ∧ ∃ v : V, G.s v i ≠ 0 ∧ G.s v j ≠ 0 ∧
    ∀ k, B.untouched k → G.s v k ≠ 0 → k = i ∨ k = j

/-- With all edges oriented left-to-right, successive currents change sign. -/
theorem Stars.turn [Nontrivial Y] (hc : c ∈ laplaceStress J W) (h : B.Turn i j) :
    c i • projected J W i = -(c j • projected J W j) := by
  classical
  obtain ⟨ne,v,hi,hj,two⟩ := h
  have same : G.s v j = G.s v i := by
    rcases B.ends v i hi with rfl|rfl
    · rw [B.left, (B.ends _ _ hj).resolve_right (B.apart _ _),B.left]
    rw [B.right, (B.ends _ _ hj).resolve_left (B.apart _ _).symm,B.right]
  apply ContinuousLinearMap.ext
  intro z
  have mem : (∑ k, c k • (J k).adjoint (J k (G.move v z))) ∈ W := hc _
  have e := (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mpr
    (by rwa [Submodule.orthogonal_orthogonal] : (∑ k, c k • (J k).adjoint
      (J k (G.move v z))) ∈ Wᗮᗮ)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ j⟩)] at e
  · simp only [G.shift,same,map_add,map_smul] at e
    rw [smul_comm (c i),smul_comm (c j),← smul_add] at e
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp e).resolve_left hi)
  intro k hk hkj
  by_cases h₀ : c k = 0
  · rw [h₀,zero_smul]
  have hk₀ : G.s v k = 0 := by
    by_contra h
    exact hkj ((two k (B.away (G.laplace_le P hc) h₀) h).resolve_left (Finset.mem_erase.mp hk).1)
  rw [G.shift,hk₀,zero_smul,map_zero,smul_zero]

/-- This also applies to any chain of successive degree-two vertices.
One nonzero stress coefficient forces every edge operator along the chain
to be a nonzero scalar multiple of the first. -/
theorem Stars.parallel [Nontrivial Y] (hc : c ∈ laplaceStress J W)
    (nz : c i ≠ 0) (path : Relation.ReflTransGen B.Turn i j) :
    c j ≠ 0 ∧ ∃ a : ℝ, a ≠ 0 ∧ projected J W j = a • projected J W i := by
  induction path with
  | refl => exact ⟨nz,1,one_ne_zero,(one_smul _ _).symm⟩
  | @tail j k _ h ih =>
    obtain ⟨hn,a,ha,eq⟩ := ih
    have e := B.turn hc h
    have hk : c k ≠ 0 := by
      intro hz
      rw [hz,zero_smul,neg_zero] at e
      exact smul_ne_zero hn (B.nonzero _) e
    refine ⟨hk,(c k)⁻¹ * (-(c j) * a),mul_ne_zero (inv_ne_zero hk)
      (mul_ne_zero (neg_ne_zero.mpr hn) ha),?_⟩
    rw [mul_smul,mul_smul,← eq,neg_smul,e,neg_neg,inv_smul_smul₀ hk]

/-- A geometric refinement of the cycle-rank bound. Among the chords,
keep just a set D. Each discarded chord must meet a nonparallel direction
along a degree-two chain. The surviving readings still determine every
physical stress, even when several chains are discarded simultaneously. -/
theorem Stars.pruned_rank [Nontrivial Y] (C D : Finset ι) (cuts : B.Cuts C)
    (discard : ∀ i ∈ C, i ∉ D → ∃ j, Relation.ReflTransGen B.Turn i j ∧
      ¬ ∃ a : ℝ, a ≠ 0 ∧ projected J W j = a • projected J W i) :
    finrank ℝ (laplaceStress J W) ≤ D.card := by
  classical
  have kill {c : ι → ℝ} (hc : c ∈ laplaceStress J W) {i : ι} (hi : i ∈ C)
      (hd : i ∉ D) : c i = 0 := by
    obtain ⟨j,path,ne⟩ := discard i hi hd
    by_contra nz
    exact ne (B.parallel hc nz path).2
  let read : laplaceStress J W →ₗ[ℝ] (D → ℝ) :=
    { toFun := fun c i => c.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : Function.Injective read := by
    intro c e eq
    apply Subtype.ext
    apply B.chords (C : Set ι) cuts (G.laplace_le P c.property) (G.laplace_le P e.property)
    intro i hi
    by_cases hd : i ∈ D
    · exact congrFun eq ⟨i,hd⟩
    exact (kill c.property hi hd).trans (kill e.property hi hd).symm
  simpa only [finrank_fintype_fun_eq_card,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective h

assert_kernel_only Stars.pruned_rank
assert_kernel_only Stars.nonzero
assert_kernel_only Stars.turn
assert_kernel_only Stars.parallel
end Incidence

end TetraStereo.Engine.RingSaddle.Passage
end
