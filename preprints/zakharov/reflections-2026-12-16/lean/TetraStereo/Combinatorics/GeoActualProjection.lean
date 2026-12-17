import TetraStereo.Combinatorics.GeoActualSite

/-! # The four projected coordinates are rational functions of the model sites. -/
namespace Zakharov.Family
open Finset Face
open scoped Classical

variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {a b c d : I}

theorem project_row {g : Family 4 n} {D : Base g 3}
    {Y : Configuration (Fin n) 3} (hp : FourCover.Pulls D Y)
    {r : Row (Fin n)} (hr : g.Global r) :
    Generated Y (fun _ => True) r := by
  obtain ⟨c,t,ht⟩ := D.span _ hr
  unfold FourCover.Pulls at hp
  choose m u hm v hv using hp
  let M := ∏ j, m j
  let p := fun j => t j * ∏ k ∈ univ.erase j, m k
  have hM : M ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => hm j)
  have scaled (j i) : M * (t j * D.b j i) = p j * (u j + ∑ k, v j k * Y i k) := by
    rw [← hv j i trivial]
    unfold M p
    rw [← prod_erase_mul _ m (mem_univ j)]
    ring
  refine ⟨M,M*c + ∑ j, p j * u j,hM,fun k => ∑ j, p j*v j k,fun i _ => ?_⟩
  rw [ht i,mul_add,mul_sum]
  simp only [scaled,mul_add,mul_sum,sum_mul,mul_assoc,sum_add_distrib,add_assoc]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j k => p j * (v j k * Y i k))]

theorem Tetra.Lift.model {P : Tetra B} (lift : P.Lift d) (h : SolidClassification) :
    let S := facet P.c d
    ∃ sites ∈ Ten.models, ∃ Y : Configuration (Fin (mass S)) 3,
      (∀ i, Y i ∈ sites) ∧ CutRules Y ∧ ∀ j : I, Generated Y (fun _ => True)
        (fun i => tetraCoord P.c (inc S i) j) := by
  obtain ⟨sites,hs,Y,mem,rules,_,D,hp,hj⟩ := lift.rules h
  exact ⟨sites,hs,Y,mem,rules,fun j => project_row hp (hj j)⟩

theorem Tetra.axis_rank (P : Tetra B) (h : SolidClassification)
    (hp : Cover.Pulls B P.coord) (hd : Distinct a b c d) (lo : 19 ≤ mass (facet P.c d)) :
    Full (fun k : Fin 2 => fun i => P.axes a b k (inc (facet P.c d) i)) := by
  let S := facet P.c d
  have narrow (x y : I) (hd : Distinct x y c d) {r s t : ℤ} (hs : s ≠ 0)
      (dep : ∀ i, S i → r + s * tetraCoord P.c i x + t * tetraCoord P.c i y = 0) :
      False := by
    have le : mass S ≤ L 3 := by
      rw [mass_filter]
      apply recurs_le stable_three
      apply B.flat (r:=1) _ (fun _ i => tetraCoord P.c i y)
      intro j
      obtain ⟨m,u,hm,w,hw⟩ := P.on_face hp hd j
      refine ⟨s*m,s*u-w 0*r,mul_ne_zero hs hm,fun _ => s*w 1-w 0*t,fun i hi => ?_⟩
      have hi' : S i := (mem_filter.mp hi).2
      rw [mul_assoc,hw i hi',Fin.sum_univ_two,Fin.sum_univ_one]
      simp only [axes,Matrix.cons_val_zero,Matrix.cons_val_one]
      linear_combination w 0 * dep i hi'
    rw [three_eq h] at le
    exact (show 19 ≤ 9 from lo.trans le).not_gt (by decide)
  intro r p dep
  have ht (i) (hi : S i) :
      r + p 0 * tetraCoord P.c i a + p 1 * tetraCoord P.c i b = 0 := by
    let j := Fintype.equivFin (Subtype S) ⟨i,hi⟩
    have eq : inc (facet P.c d) j = i := inc_equiv S i hi
    simpa only [Fin.sum_univ_two,eq,axes,Matrix.cons_val_zero,Matrix.cons_val_one,add_assoc]
      using dep j
  have p0 : p 0 = 0 := by
    by_contra ne
    exact narrow a b hd ne ht
  have p1 : p 1 = 0 := by
    by_contra ne
    refine narrow b a (by unfold Distinct at hd ⊢;grind) (r:=r) (t:=p 0) ne ?_
    intro i hi
    linear_combination ht i hi
  refine ⟨?_,fun j => by fin_cases j <;> assumption⟩
  simpa [Fin.sum_univ_two,p0,p1] using dep ⟨0,lt_of_lt_of_le (by decide : 0 < 19) lo⟩

assert_kernel_only Tetra.axis_rank
assert_kernel_only Tetra.Lift.model
end Zakharov.Family
