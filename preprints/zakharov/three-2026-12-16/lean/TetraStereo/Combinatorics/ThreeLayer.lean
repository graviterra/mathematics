import TetraStereo.Combinatorics.ThreeLayerFrame

/-! # Defect bounds on four-dimensional layers

An affine relation is determined by at most 31 coefficients. For a
quadratic relation we save an extra four coefficients. Fix four labels
in the first frame and choose a second frame off a hyperplane through
those four. Multiplication by the hyperplane equation separates the two
parts of this nine-label set.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] {v : ι → Space p 4}

theorem three_affine (hv : Hollow p v) :
    ∃ E : Finset ι, E.card ≤ 31 ∧
      ∀ w : ι → ZMod p, Kills v w 2 → (∀ i ∈ E, w i = 0) → ∀ i, w i = 0 := by
  by_cases h : Fintype.card ι ≤ 31
  · exact ⟨univ,by simpa,fun _ _ z i => z i (mem_univ i)⟩
  have h36 := small_cap hv le_rfl
  obtain ⟨A,_,size,ind⟩ := layer_frame hv univ (by rw [card_univ]; omega)
  refine ⟨Aᶜ,by rw [card_compl]; omega,?_⟩
  exact fun w kill z => ind w kill (fun i hi => z i (mem_compl.mpr hi))

omit [Fintype ι] in
theorem four_zero_form (v : ι → Space p 4) (A : Finset ι) (hs : A.card = 4) :
    ∃ u : Option (Fin 4) → ZMod p, u ≠ 0 ∧ ∀ i ∈ A, layer_read u (v i) = 0 := by
  let F (u : Option (Fin 4) → ZMod p) (i : ↥A) := layer_read u (v i.val)
  obtain ⟨u,t,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,
      Fintype.card_coe,hs,ZMod.card]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by decide))
  refine ⟨u-t,sub_ne_zero.mpr ne,fun i hi => ?_⟩
  have h := congrFun e (⟨i,hi⟩ : ↥A)
  simp only [F,layer_read,Pi.sub_apply,sub_mul,sum_sub_distrib] at h ⊢
  linear_combination h

theorem layer_product {w : ι → ZMod p} (kill : Kills v w 3)
    (u : Option (Fin 4) → ZMod p) :
    Kills v (fun i => w i * layer_read u (v i)) 2 := by
  intro l hl
  have expand (i : ι) :
      w i * layer_read u (v i) * mon l (v i) =
      u none * (w i * mon l (v i)) +
      ∑ j, u (some j) * (w i * mon (j :: l) (v i)) := by
    rw [layer_read,mul_add,add_mul,mul_sum,sum_mul]
    simp only [mon,List.map_cons,List.prod_cons]
    ring_nf
  simp only [expand,sum_add_distrib,←mul_sum,kill l (by omega),mul_zero,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [←mul_sum,kill (j :: l) (by simp; omega),mul_zero]

theorem three_quadratic_fit (hv : Hollow p v) {b : ℕ} (small : Fintype.card ι ≤ b + 9)
    (lb : 22 ≤ b) :
    ∃ E : Finset ι, E.card ≤ b ∧
      ∀ w : ι → ZMod p, Kills v w 3 → (∀ i ∈ E, w i = 0) → ∀ i, w i = 0 := by
  by_cases h : Fintype.card ι ≤ b
  · exact ⟨univ,by simpa,fun _ _ z i => z i (mem_univ i)⟩
  obtain ⟨A,_,size,ind⟩ := layer_frame hv univ (by rw [card_univ]; omega)
  obtain ⟨D,sub,four⟩ := exists_subset_card_eq (show 4 ≤ A.card by omega)
  obtain ⟨u,ne,zero⟩ := four_zero_form v D four
  let Z := univ.filter fun i => layer_read u (v i) = 0
  have capZ := layer_cap hv Z ne (fun _ hi => (mem_filter.mp hi).2)
  obtain ⟨B,hB,five,full⟩ := layer_frame hv Zᶜ (by rw [card_compl]; omega)
  have avoid (i) (hi : i ∈ B) : layer_read u (v i) ≠ 0 :=
    fun eq => mem_compl.mp (hB hi) (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have dis : Disjoint D B := disjoint_left.mpr fun i hd hb => avoid i hb (zero i hd)
  refine ⟨(D ∪ B)ᶜ,by rw [card_compl,card_union_of_disjoint dis]; omega,?_⟩
  intro w kill z
  have prod (i) (hi : i ∉ B) : w i * layer_read u (v i) = 0 := by
    by_cases hd : i ∈ D
    · rw [zero i hd,mul_zero]
    · rw [z i (by simp [hd,hi]),zero_mul]
  have kw := full _ (layer_product kill u) prod
  apply ind w (fun l hl => kill l (by omega))
  intro i hi
  by_cases hb : i ∈ B
  · exact (mul_eq_zero.mp (kw i)).resolve_right (avoid i hb)
  · exact z i (by simp [hb,show i ∉ D from fun hd => hi (sub hd)])

theorem three_quadratic_strong (hv : Hollow p v) :
    ∃ E : Finset ι, E.card ≤ 27 ∧
      ∀ w : ι → ZMod p, Kills v w 3 → (∀ i ∈ E, w i = 0) → ∀ i, w i = 0 :=
  three_quadratic_fit hv (small_cap hv le_rfl) (by decide)

theorem three_quadratic (hv : Hollow p v) :
    ∃ E : Finset ι, E.card ≤ 29 ∧
      ∀ w : ι → ZMod p, Kills v w 3 → (∀ i ∈ E, w i = 0) → ∀ i, w i = 0 := by
  obtain ⟨E,size,test⟩ := three_quadratic_strong hv
  exact ⟨E,by omega,test⟩

assert_kernel_only three_affine
assert_kernel_only three_quadratic_strong
assert_kernel_only three_quadratic
#print axioms Zakharov.Lattice.three_affine
#print axioms Zakharov.Lattice.three_quadratic_strong
end Zakharov.Lattice
