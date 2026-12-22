import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderPointAffine

/-!
# Constant shifts and force recovery on the fixed locus

The fixed part of the resonant subspace is the exact set of constant
force discrepancies. At a position with no reversing coordinate it is
also the exact set of all pointwise discrepancies.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h t k : ℝ} {x y d : X}

variable [FiniteDimensional ℝ X]

theorem Split.fixed_preimage (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0) :
    fixedSpace A T L ≤ (fixedSpace A T L).map A.toLinearMap := by
  intro x hx
  let W := quiet A T L
  obtain ⟨n,B,k,u⟩ := quiet_basis r.symm hl hn T
  have hw : x ∈ W := by
    rw [show W = resonantSpace A T L from quiet_eq_span r.symm hl hn T]
    exact hx.1
  let y : W := ⟨x,hw⟩
  have eq : ∑ i, ⟪B i,y⟫_ℝ • (B i : X) = x := by
    simpa only [map_sum,map_smul] using congrArg W.subtype (B.sum_repr' y)
  rw [← eq]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hs : changesSign L (k i)
  · have z : ⟪B i,y⟫_ℝ = 0 := hx.2 _ (Submodule.subset_span ⟨k i,u i,hs⟩)
    simp [z]
  · have b : (B i : X) ∈ fixedSpace A T L :=
      ⟨Submodule.subset_span ⟨k i,u i⟩,(u i).perp_flipSpace r.symm hs⟩
    have hne : -(k i ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (u i).positive.ne')
    exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ hne).mp
      ⟨_,b,(u i).mode⟩)

theorem Split.constant_shift_full (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hd : d ∈ fixedSpace A T L) :
    ∃ V, Complete (fun x => F x - d) ∧ ContDiff ℝ 1 (fun x => F x - d) ∧
      Work (fun x => F x - d) V ∧
      observation F L = observation (fun x => F x - d) L := by
  obtain ⟨c,hc,eq⟩ := r.fixed_preimage hl hn ((fixedSpace A T L).neg_mem hd)
  have dark : T c = 0 := by
    apply quiet_dark hl hn
    rw [quiet_eq_span r.symm hl hn]
    exact hc.1
  let R := LinearIsometryEquiv.refl ℝ X
  have heq : (fun x => F x - d) = (fun x => R.symm (F (R x + c))) := by
    funext x
    change F x - d = F (x+c)
    rw [r.shift c dark,show A c = -d from eq,sub_eq_add_neg]
  rw [heq]
  exact ⟨_,pull_complete r.complete R c,pull_regular r.regular R c,pull_work r.work R c,
    r.pull_equivalent hl hn (fun x => by simp [R]) hc r.complete r.regular (fun _ _ => rfl)⟩

theorem Split.constant_shift (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hd : d ∈ fixedSpace A T L) :
    ∃ V, Work (fun x => F x - d) V ∧
      observation F L = observation (fun x => F x - d) L := by
  obtain ⟨V,_,_,hv,he⟩ := r.constant_shift_full hl hn hd
  exact ⟨V,hv,he⟩

theorem Split.fixed_le_missedAt (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (x : X) : (fixedSpace A T L : Set X) ⊆ missedAt F L x := by
  intro d hd
  obtain ⟨V,hv,he⟩ := r.constant_shift hl hn hd
  exact ⟨_,V,L,hv,he,sub_sub_cancel _ _⟩

theorem Split.missedAt_fixed (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hx : x ∈ (flipSpace A T L)ᗮ) :
    missedAt F L x = (fixedSpace A T L : Set X) :=
  Set.Subset.antisymm (r.missedAt_fixed_le hl hn hx) (r.fixed_le_missedAt hl hn x)

theorem Split.constant_shift_iff (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0) :
    (∃ V M, Work (fun x => F x - d) V ∧
      observation F L = observation (fun x => F x - d) M) ↔ d ∈ fixedSpace A T L := by
  constructor
  · rintro ⟨V,M,hv,he⟩
    exact r.missedAt_fixed_le hl hn ((flipSpace A T L)ᗮ.zero_mem)
      ⟨_,V,M,hv,he,sub_sub_cancel _ _⟩
  · intro hd
    obtain ⟨V,hv,he⟩ := r.constant_shift hl hn hd
    exact ⟨V,L,hv,he⟩

assert_kernel_only Split.fixed_preimage
assert_kernel_only Split.constant_shift_full
assert_kernel_only Split.constant_shift
assert_kernel_only Split.fixed_le_missedAt
assert_kernel_only Split.missedAt_fixed
assert_kernel_only Split.constant_shift_iff

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
