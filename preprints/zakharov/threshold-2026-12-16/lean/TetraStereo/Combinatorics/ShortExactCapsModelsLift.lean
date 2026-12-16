import TetraStereo.Combinatorics.ShortExactCapsModelsForced
import TetraStereo.Combinatorics.ShortExactRuleProject
import TetraStereo.Combinatorics.ShortExactSimplexShadow

/-!
# Every heavy simplex facet has a lift with the original labelled projection

The forced direction gives a terminal rank-three test on the facet.
The model coordinates span the same rational rows as that test.
Thus the entire restricted configuration, including the three fixed
coordinates of the parent, is recovered on the original labels.
-/
namespace Zakharov.Transport
open Finset Last Ten EmptySimplexPacking
open scoped Classical

variable {m n p q : ℕ} {P : Configuration (Fin m) 3} {S : Finset (Fin m)}

theorem generated_of_chart {Y : Configuration (Fin n) 3} {r : Row (Fin n)}
    (mem : (fun i => (r i : ℚ)) ∈ integralRows (chartRows Y)) :
    Generated Y (fun _ => True) r := by
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  let D := ∏ j, (u j).den
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun j _ => (u j).den_ne_zero
  have coeff (j) : ∃ a : ℤ, (a : ℚ) = D * u j := by
    obtain ⟨t,ht⟩ := dvd_prod_of_mem (fun k => (u k).den) (mem_univ j)
    refine ⟨(t : ℤ) * (u j).num,?_⟩
    change D = _ at ht
    rw [ht,Nat.cast_mul,mul_comm ((u j).den : ℚ),mul_assoc,Rat.den_mul_eq_num,
      Int.cast_mul,Int.cast_natCast]
  choose a ha using coeff
  refine ⟨D,a 0,by exact_mod_cast hD,fun j => a j.succ,fun i _ => ?_⟩
  have eq : (r i : ℚ) = u 0 + ∑ j : Fin 3, u j.succ * (Y i j : ℚ) := by
    simpa [Matrix.row,sum_apply,chartRows,Fin.sum_univ_succ] using congrFun hu.symm i
  apply Int.cast_injective (α:=ℚ)
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_sum,ha,eq,mul_add,mul_sum,
    mul_assoc]

private theorem models_small :
    models.all (fun sites => sites.all (fun a => decide (∀ j, (a j).natAbs ≤ 6))) = true := by
  decide +kernel

variable [Fact q.Prime]

theorem lift_of_root (hq : 2^1048576 < q) (big : 19 ≤ #S)
    {Z : Fin #S → Fin 4 → ZMod q} {A : Matrix (Fin (3+1)) (Fin #S) ℤ}
    (hz : Hollow q Z) (hr : Root Z A)
    (rows : ∀ j, (fun i => (P (S.equivFin.symm i).val j : ℚ)) ∈ integralRows A) :
    Simplex.Lift P S := by
  obtain ⟨b,hb,ho,gen⟩ := saturation ⟨0,by clear hq; omega⟩ hr.1 hr.2.1
  have hg : Four.Cuts b := Four.cuts hq hz hr gen
  have many : 8 < #(univ.image (fun i l => b l i)) := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ 2 (fun z _ => by
      rw [← L_one]
      exact hg (r:=0) (by decide) _ (fun _ _ => 0) (fun j =>
        ⟨1,z j,one_ne_zero,0,fun i hi => by simpa using congrFun (mem_filter.mp hi).2 j⟩))
    rw [card_univ,Fintype.card_fin] at le
    clear hq
    omega
  rcases Slice.Spatial.Grid.solid b hb ho many with proj|⟨sites,hs,Y,mem,pull⟩
  · exact (Four.no_projects hq hz hr gen big proj).elim
  have bd (i) : ∀ j, (Y i j).natAbs ≤ 6 := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp models_small _ hs) _ (mem i))
  refine ⟨Four.twenty hq hz hr,sites,hs,Y,mem,Four.to_cut_rules hq hz hr gen pull bd,
    fun j => generated_of_chart ?_⟩
  rw [← chart_span hr.1 gen pull]
  exact rows j

variable {K : Type} [Field K] [Finite K] [Fact p.Prime] [Algebra (ZMod p) K]
    {X : Fin m → Fin 2 → K} {Y : Fin m → Fin 2 → ZMod q}

theorem model_seven_false (hp : 2^1048576 < p) (hq : 2^1048576 < q)
    (lo : 42 < m) (large : 2 * L 4 < m) (hi : m ≤ 126) (gap : weak p 5 < m)
    (hx : Readout p (Plane.point (reduce p P) X)) (hy : Hollow q (Plane.point (reduce q P) Y))
    (tr : RowsTransfer (Plane.point (reduce p P) X) (Plane.point (reduce q P) Y))
    (hg : Flats (fun j i => P i j)) (mem : ∀ i, P i ∈ model7) : False := by
  apply lo.not_ge
  refine model_seven hq hg hy mem (fun d big => ?_)
  have cert : model7.all (fun a => decide (∀ j, (a j).natAbs ≤ 4)) := by decide +kernel
  have bd (i) : ∀ j, (P i j).natAbs ≤ 4 := of_decide_eq_true (List.all_eq_true.mp cert _ (mem i))
  obtain ⟨T,sub,v,nv,hu⟩ := model_seven_forced hp lo large hi gap hx hg mem d
  obtain ⟨Z,A,hz,hr,rows⟩ := hu.plane_root_rows nv sub hp hq hi (simplex_plane d)
    hx hy tr big bd
  exact lift_of_root hq big hz hr rows

assert_kernel_only generated_of_chart
assert_kernel_only lift_of_root
assert_kernel_only model_seven_false
#print axioms Zakharov.Transport.model_seven_false
end Zakharov.Transport
