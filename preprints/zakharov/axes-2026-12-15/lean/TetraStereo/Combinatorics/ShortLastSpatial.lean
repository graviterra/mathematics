import TetraStereo.Combinatorics.ShortLastFlat
import TetraStereo.Combinatorics.SmallSpatialCovers
import TetraStereo.Combinatorics.SmallSpatialProject

/-! # A terminal spatial projection over one prime -/
namespace Zakharov.Last
open Finset Family EmptySimplexPacking Slice.Spatial.Grid
open scoped Classical

variable {n p t : ℕ}

/-- Saturation retains the number of nonconstant directions. -/
theorem saturation (o : Fin n) {A : Matrix (Fin (t+1)) (Fin n) ℤ}
    (ha : Short.Rows 126 A) (ht : Short.terminal A) :
    ∃ b : Fin t → Row (Fin n), Full b ∧ HollowImage b ∧
      ∀ j : Fin t, ∃ c : ℤ, ∃ a : Fin t → ℤ, ∀ i,
        A j.succ i = c + ∑ l, a l * b l i := by
  obtain ⟨k,hk,b,full,ho,_,gen⟩ := saturated_projection o ha ht
  have eq (j) := gen (A.row j) (Submodule.subset_span ⟨j,rfl⟩)
  have le := ShortExtend.row_count A (fun i l => (b l i : ℚ)) ha.independent (fun j => by
    obtain ⟨c,a,e⟩ := eq j
    exact ⟨c,fun l => (a l : ℚ),fun i => by
      simpa only [Matrix.row,Int.cast_add,Int.cast_sum,Int.cast_mul] using
        congrArg (Int.cast (R:=ℚ)) (e i)⟩)
  have : k = t := by omega
  subst k
  exact ⟨b,full,ho,fun j => eq j.succ⟩

/-- The spatial projection is a hollow integer image. Its flat counts
are bounded even though no height bound was put on the saturated basis. -/
theorem spatial_image [Fact p.Prime] (hp : 2^1048576 < p) (hn : 42 < n)
    {X : Fin n → Fin 5 → ZMod p} (hX : Hollow p X)
    {A : Matrix (Fin (3+1)) (Fin n) ℤ} (h : Root X A) :
    ∃ b : Fin 3 → Row (Fin n), Full b ∧ Flats b ∧
      (Projects b ∨ Ten.Covered (fun i l => b l i)) := by
  obtain ⟨b,hb,ho,gen⟩ := saturation ⟨0,by omega⟩ h.1 h.2.1
  have hc := small_cost_prime hp (show 3 ≤ 6 by decide)
  have hg : Flats b := by
    intro r hr S v hv
    rw [← through_four Fact.out hp _ (show 2+r ≤ 4 by omega)]
    exact flat_prime (t:=3) (d:=2) hX h.1 hc h.2.2 gen S v hv
  refine ⟨b,hb,hg,solid b hb ho ?_⟩
  have le := card_le_mul_card_image (f:=fun i l => b l i) univ 4 (fun z _ => by
    rw [← L_two]
    refine hg (r:=0) (by decide) _ (fun _ _ => 0) (fun j => ?_)
    exact ⟨1,z j,one_ne_zero,0,fun i hi => by
      simpa using congrFun (mem_filter.mp hi).2 j⟩)
  rw [card_univ,Fintype.card_fin] at le
  omega

/-- Separate a planar count from the finite list of spatial charts.
The chart bounds are applied separately. -/
theorem spatial_alternatives [Fact p.Prime] (hp : 2^1048576 < p)
    (hn : 42 < n) (hd : 2 * L 4 < n)
    {X : Fin n → Fin 5 → ZMod p} (hX : Hollow p X)
    {A : Matrix (Fin (3+1)) (Fin n) ℤ} (h : Root X A) :
    2*n ≤ 3*L 4 + 27 ∨
      ∃ b : Fin 3 → Row (Fin n), Full b ∧ Flats b ∧ Ten.Covered (fun i l => b l i) := by
  obtain ⟨b,hb,hg,hp'|hc⟩ := spatial_image hp hn hX h
  · exact .inl (project_bound hb hg hp' hd hn)
  · exact .inr ⟨b,hb,hg,hc⟩

assert_kernel_only saturation
assert_kernel_only spatial_image
assert_kernel_only spatial_alternatives
end Zakharov.Last
