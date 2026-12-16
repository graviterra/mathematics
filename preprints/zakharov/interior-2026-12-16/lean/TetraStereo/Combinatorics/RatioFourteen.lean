import TetraStereo.Combinatorics.RatioFourteenFrame

/-! # A cubic relation and a fresh cubic evaluation require fourteen labels

Each positive degree costs at least four more supporting points.
Multiply a relation by a nonzero affine form vanishing on four chosen
labels. This drops one degree while discarding four labels. The product
cannot vanish identically, as those four labels are affinely independent
and the form vanishes nowhere else on the array.
-/
namespace Zakharov.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction Lattice
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {q : Space p 4} {w h : ι → ZMod p}

theorem affine_product {k : ℤ} {d : ι → ZMod p} (kd : Kills v d (k+1))
    (u : Option (Fin 4) → ZMod p) : Kills v (fun i => d i * layer_read u (v i)) k := by
  intro l hl
  have expand (i : ι) :
      d i * layer_read u (v i) * mon l (v i) =
      u none * (d i * mon l (v i)) +
      ∑ j, u (some j) * (d i * mon (j :: l) (v i)) := by
    rw [layer_read,mul_add,add_mul,mul_sum,sum_mul]
    simp only [mon,List.map_cons,List.prod_cons]
    ring_nf
  simp only [expand,sum_add_distrib,←mul_sum,kd l (by omega),mul_zero,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [←mul_sum,kd (j :: l) (by simp; omega),mul_zero]

theorem Eval.degree_support (hw : Eval v q w) (hv : Hollow p v)
    (fresh : ∀ i, v i ≠ q) (kill : Kills v h 4) (ne : h ≠ 0)
    (k : ℕ) {d : ι → ZMod p} (kd : Kills v d ((k : ℤ)+1)) (nd : d ≠ 0)
    (S : Finset ι) (outside : ∀ i, i ∉ S → d i = 0) : 4*k + 2 ≤ S.card := by
  induction k generalizing d S with
  | zero =>
    by_contra! small
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nd
    have si : i ∈ S := by by_contra out; exact hi (outside i out)
    have van (j) (nj : j ≠ i) : d j = 0 :=
      outside j fun sj => nj (card_le_one.mp (by omega) j sj i si)
    have mass : ∑ i, d i = 0 := by simpa [mon] using kd [] (by simp)
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ => van j)] at mass
    exact hi mass
  | succ k ih =>
    have low : Kills v d 2 := fun l hl => kd l (by omega)
    have large (U : Finset ι) (off : ∀ i, i ∉ U → d i = 0) : 5 < U.card := by
      by_contra! le
      exact nd (funext (hw.affine_five hv fresh kill ne U le low off))
    have size := large S outside
    obtain ⟨A,sub,four⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
    obtain ⟨u,nu,van⟩ := four_zero_form v A four
    let e (i) := d i * layer_read u (v i)
    have ke : Kills v e ((k : ℤ)+1) := affine_product (by
      rw [Nat.cast_succ] at kd
      exact kd) u
    have nz : e ≠ 0 := by
      intro ez
      let Z := univ.filter fun i => layer_read u (v i) = 0
      have cap := hw.affine_cap hv fresh kill ne Z nu (fun _ hi => (mem_filter.mp hi).2)
      have ge := large Z (fun i hi => (mul_eq_zero.mp (show d i * layer_read u (v i) = 0
        from congrFun ez i)).resolve_right (fun z => hi (mem_filter.mpr ⟨mem_univ _,z⟩)))
      omega
    have off (i) (hi : i ∉ S \ A) : e i = 0 := by
      by_cases si : i ∈ S
      · have ai : i ∈ A := by by_contra out; exact hi (mem_sdiff.mpr ⟨si,out⟩)
        simp [e,van i ai]
      simp [e,outside i si]
    have step := ih ke nz (S \ A) off
    rw [card_sdiff_of_subset sub,four] at step
    omega

theorem Eval.fourteen (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 4) (ne : h ≠ 0) : 14 ≤ Fintype.card ι := by
  simpa using hw.degree_support hv fresh kill ne 3 kill ne univ (by simp)

assert_kernel_only affine_product
assert_kernel_only Eval.degree_support
assert_kernel_only Eval.fourteen
#print axioms Zakharov.Ratio.Eval.fourteen
end Zakharov.Ratio
