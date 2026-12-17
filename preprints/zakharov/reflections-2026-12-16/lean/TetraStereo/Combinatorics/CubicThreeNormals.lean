import TetraStereo.Combinatorics.TwoExposeSite
import TetraStereo.Combinatorics.CubicContract

/-! # Three distinct carriers have independent separating forms

Choose each form so that it vanishes on its carrier and is positive
at both other sites. Evaluation on the three sites gives a matrix with
zero diagonal and positive off-diagonal entries. Its determinant is
the sum of the two strictly positive cyclic products.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ} {f g h : Form5}

theorem Site.value_zero (hq : Site b F q)
    (van : ∀ i ∈ F, valueAt (fun l => b l i) f = 0) : valueAt q f = 0 := by
  obtain ⟨A,⟨θ,nn,mem,mass,eq⟩,_,af,_⟩ := hq.source
  have zero : ∑ i, θ i * ((f none : ℝ) + ∑ j, (f (some j) : ℝ) * b j i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ A
    · have t : (f none : ℝ) + ∑ j, (f (some j) : ℝ) * b j i = 0 := by
        simpa [valueAt] using congrArg (fun x : ℚ => (x : ℝ)) (van i (af hi))
      rw [t,mul_zero]
    rw [le_antisymm (le_of_not_gt (mt (mem i).mpr hi)) (nn i),zero_mul]
  simp only [mul_add,sum_add_distrib,←sum_mul,mass,one_mul,mul_sum] at zero
  rw [sum_comm] at zero
  simp only [mul_left_comm (θ _),←mul_sum,eq] at zero
  change f none + ∑ j, f (some j) * (q j : ℚ) = 0
  exact_mod_cast zero

theorem cubic_site_normal (hq : Site b F q) (hr : Site b G r) (hs : Site b H s)
    (fg : F ≠ G) (fh : F ≠ H) :
    ∃ f : Form5, (∀ i ∈ F, valueAt (fun l => b l i) f = 0) ∧
      valueAt q f = 0 ∧ 0 < valueAt r f ∧ 0 < valueAt s f := by
  obtain ⟨t,⟨a,u,ht⟩,zero,tq,tr,ts⟩ := site_expose hq hr hs fg.symm fh.symm
  let v : Form5 := fun j => (j.elim a u : ℤ)
  have eq (x : Fin 5 → ℤ) : valueAt x v = (t x : ℚ) := by
    simp [valueAt,v,ht]
  refine ⟨v,fun i hi => ?_,?_,?_,?_⟩
  · rw [eq,zero i hi,Int.cast_zero]
  · rw [eq,tq,Int.cast_zero]
  · rw [eq];exact_mod_cast tr
  · rw [eq];exact_mod_cast ts

theorem three_normals_independent
    (fq : valueAt q f = 0) (gr : valueAt r g = 0) (hs : valueAt s h = 0)
    (fr : 0 < valueAt r f) (fs : 0 < valueAt s f)
    (gq : 0 < valueAt q g) (gs : 0 < valueAt s g)
    (hq : 0 < valueAt q h) (hr : 0 < valueAt r h) :
    LinearIndependent ℚ ![f,g,h] := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  rw [Fin.sum_univ_three] at ha
  change a 0 • f + a 1 • g + a 2 • h = 0 at ha
  have eq := congrArg (valueAt q) ha
  have er := congrArg (valueAt r) ha
  have es := congrArg (valueAt s) ha
  simp only [map_add,map_smul,map_zero,smul_eq_mul,fq,mul_zero,zero_add] at eq
  simp only [map_add,map_smul,map_zero,smul_eq_mul,gr,mul_zero,add_zero] at er
  simp only [map_add,map_smul,map_zero,smul_eq_mul,hs,mul_zero,add_zero] at es
  let D := valueAt r f * valueAt s g * valueAt q h +
    valueAt s f * valueAt q g * valueAt r h
  have det : 0 < D := add_pos (mul_pos (mul_pos fr gs) hq) (mul_pos (mul_pos fs gq) hr)
  have a0 : a 0 = 0 := by
    refine (mul_eq_zero.mp (show a 0 * D = 0 from ?_)).resolve_right det.ne'
    unfold D
    linear_combination (valueAt s g * valueAt q h) * er +
      (valueAt q g * valueAt r h) * es - (valueAt s g * valueAt r h) * eq
  rw [a0,zero_mul,zero_add] at er es
  have a1 := (mul_eq_zero.mp es).resolve_right gs.ne'
  have a2 := (mul_eq_zero.mp er).resolve_right hr.ne'
  fin_cases i <;> assumption

theorem three_normals (hq : Site b F q) (hr : Site b G r) (hs : Site b H s)
    (fg : F ≠ G) (fh : F ≠ H) (gh : G ≠ H) :
    ∃ f g h : Form5, (∀ i ∈ F, valueAt (fun l => b l i) f = 0) ∧
      (∀ i ∈ G, valueAt (fun l => b l i) g = 0) ∧
      (∀ i ∈ H, valueAt (fun l => b l i) h = 0) ∧
      valueAt q f = 0 ∧ valueAt r g = 0 ∧ valueAt s h = 0 ∧
      0 < valueAt r f ∧ 0 < valueAt s f ∧ 0 < valueAt q g ∧ 0 < valueAt s g ∧
      0 < valueAt q h ∧ 0 < valueAt r h ∧ LinearIndependent ℚ ![f,g,h] := by
  obtain ⟨u,zu,uq,ur,us⟩ := cubic_site_normal hq hr hs fg fh
  obtain ⟨v,zv,vr,vq,vs⟩ := cubic_site_normal hr hq hs fg.symm gh
  obtain ⟨w,zw,ws,wq,wr⟩ := cubic_site_normal hs hq hr fh.symm gh.symm
  exact ⟨u,v,w,zu,zv,zw,uq,vr,ws,ur,us,vq,vs,wq,wr,
    three_normals_independent uq vr ws ur us vq vs wq wr⟩

theorem three_normals_rank {K : Submodule ℚ Form5}
    (ind : LinearIndependent ℚ ![f,g,h]) (mf : f ∈ K) (mg : g ∈ K) (mh : h ∈ K) :
    3 ≤ Module.finrank ℚ K := by
  let v (i : Fin 3) : K := ⟨![f,g,h] i,by fin_cases i <;> assumption⟩
  have li : LinearIndependent ℚ v := LinearIndependent.of_comp K.subtype ind
  simpa using li.fintype_card_le_finrank

assert_kernel_only Site.value_zero
assert_kernel_only cubic_site_normal
assert_kernel_only three_normals_independent
assert_kernel_only three_normals
assert_kernel_only three_normals_rank
#print axioms Zakharov.Lattice.three_normals
#print axioms Zakharov.Lattice.three_normals_rank
end Zakharov.Lattice
