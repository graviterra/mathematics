import TetraStereo.Combinatorics.UniversalFiberGeoRoot

/-! # A finite test for the whole real fiber

A job uses one fixed rational guard, one moving discriminant and one
scalar comparison per input. A successful job gives the common point
itself. No density or limiting argument is needed.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber
open HexagonStrip Germ
open scoped InnerProductSpace
noncomputable section

def readout (j : Job) (r : Moving) (t : ℝ) : Prop :=
  let z := center j
  0 ≤ (dot r.a z.u : ℝ) * Real.sqrt (rad j.1.1 t) +
      (dot r.a z.v : ℝ) * Real.sqrt (rad j.1.2 t) +
      (dot r.a z.w : ℝ) * Real.sqrt (delta j t) + ((-r.s : ℚ) : ℝ) * Real.sqrt (rad r t)

def Accept (L : List Moving) (j : Job) (t : ℝ) : Prop :=
  0 < denom j ∧ 0 ≤ delta j t ∧ ∀ r ∈ L, readout j r t

theorem readout_iff (j : Job) (r : Moving) (t : ℝ) :
    readout j r t ↔ (face t r).Pass (point j t) := by
  simp only [readout,Face.Pass,face,point,inner_add_right,real_inner_smul_right,
    lift_dot,Rat.cast_neg,neg_mul,← sub_eq_add_neg,sub_nonneg]
  ring_nf

theorem accept_iff (L : List Moving) (j : Job) (t : ℝ)
    (ok : ∀ r ∈ L, 0 ≤ rad r t) (mem : j ∈ jobs L) :
    Accept L j t ↔
      0 < denom j ∧ 0 ≤ delta j t ∧ Feasible (L.map (face t)) (point j t) := by
  obtain ⟨h,s⟩ := List.mem_product.mp mem
  obtain ⟨a,b⟩ := group_valid L t ok _ h
  simp only [Accept,readout_iff,Feasible,Pass,List.forall_mem_map]
  exact ⟨fun ⟨n,d,g⟩ => ⟨n,d,root_unit j t a b n s d,g⟩,fun ⟨n,d,_,g⟩ => ⟨n,d,g⟩⟩

theorem realizable_iff (L : List Moving) (t : ℝ) :
    Realizable L t ↔ (∀ r ∈ L, 0 ≤ rad r t) ∧ ∃ j ∈ jobs L, Accept L j t := by
  refine and_congr_right fun ok => ⟨fun yes => ?_,fun hit => ?_⟩
  · obtain ⟨p,hp,m,f,bind⟩ := choose_group L t yes
    obtain ⟨a,b⟩ := group_valid L t ok _ hp
    obtain ⟨s,hs,d,e⟩ := root_exists p t a b m f.1 bind
    have mem : (p,s) ∈ jobs L := List.mem_product.mpr ⟨hp,hs⟩
    refine ⟨_,mem,(accept_iff L _ t ok mem).mpr ⟨(denom_pos _).mpr bind.1,d,?_⟩⟩
    rwa [e]
  · obtain ⟨j,hj,h⟩ := hit
    exact ⟨point j t,((accept_iff L j t ok hj).mp h).2.2⟩

assert_kernel_only readout_iff
assert_kernel_only accept_iff
assert_kernel_only realizable_iff
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber
