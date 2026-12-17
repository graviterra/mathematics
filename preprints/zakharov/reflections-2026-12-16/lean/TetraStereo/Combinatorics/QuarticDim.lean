import TetraStereo.Combinatorics.ThreeLayerFrame

/-! # Small affine spans in a hollow configuration

When all labels are in the affine span of fewer points than there are
homogeneous coordinates, one coordinate can be dropped. This gives the
plane and line caps even when the given points are not labels.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p d t : ℕ} [Fact p.Prime]

def testAffine (a : Option (Fin d) → ZMod p) (x : Space p d) :=
  a none + ∑ j, a (some j) * x j

def InHull (v : ι → Space p d) (z : Fin t → Space p d) : Prop :=
  ∀ i u, (∀ j, testAffine u (z j) = 0) → testAffine u (v i) = 0

omit [Fintype ι] [Fact p.Prime] in
theorem InHull.drop {v : ι → Space p (d+1)} {z : Fin t → Space p (d+1)}
    (h : InHull v z) (k : Fin (d+1)) :
    InHull (fun i j => v i (k.succAbove j)) (fun i j => z i (k.succAbove j)) := by
  intro i u hu
  let a : Space p (d+1) := k.insertNth 0 (fun j => u (some j))
  let b (j : Option (Fin (d+1))) := j.elim (u none) a
  have eq (x : Space p (d+1)) : testAffine b x = testAffine u (fun j => x (k.succAbove j)) := by
    unfold testAffine
    rw [Fin.sum_univ_succAbove _ k]
    simp [b,a]
  rw [←eq]
  exact h i b fun j => by rw [eq]; exact hu j

omit [Fintype ι] in
theorem InHull.project {v : ι → Space p (d+1)} {z : Fin t → Space p (d+1)}
    (h : InHull v z) (hv : Hollow p v) (ht : t ≤ d+1) (pos : 0 < t) :
    ∃ k : Fin (d+1), Hollow p (fun i j => v i (k.succAbove j)) := by
  let F (u : Option (Fin (d+1)) → ZMod p) (i : Fin t) := testAffine u (z i)
  obtain ⟨u,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,
      Fintype.card_fin,ZMod.card]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega))
  let a := u-y
  have van (l) : testAffine a (z l) = 0 := by
    have h := congrFun e l
    simp only [F,testAffine,a,Pi.sub_apply,sub_mul,sum_sub_distrib] at h ⊢
    linear_combination h
  obtain ⟨k,hk⟩ : ∃ k, a (some k) ≠ 0 := by
    by_contra! no
    apply sub_ne_zero.mpr ne
    funext j
    cases j with
    | none => simpa [testAffine,no] using van ⟨0,pos⟩
    | some j => exact no j
  refine ⟨k,?_⟩
  intro g hg i j
  apply hv g _ i j
  have hz (r) : ∑ l, v (g l) (k.succAbove r) = 0 := by
    simpa only [sum_apply,Pi.zero_apply] using congrFun hg r
  have sum0 (l) : ∑ j, a (some j) * v (g l) j = -a none :=
    eq_neg_of_add_eq_zero_right (h _ _ van)
  have dot : ∑ j, a (some j) * (∑ l, v (g l) j) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [sum0,nsmul_eq_mul]
  rw [Fin.sum_univ_succAbove _ k] at dot
  simp only [hz,mul_zero,sum_const_zero,add_zero] at dot
  funext l
  simp only [sum_apply,Pi.zero_apply]
  by_cases e : l = k
  · subst l
    exact (mul_eq_zero.mp dot).resolve_left hk
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
  exact hz j

theorem plane_four {v : ι → Space p 4} {z : Fin 3 → Space p 4}
    (hv : Hollow p v) (h : InHull v z) : Fintype.card ι ≤ 4 := by
  obtain ⟨k,hk⟩ := h.project hv (by decide) (by decide)
  obtain ⟨_,hr⟩ := (h.drop k).project hk (by decide) (by decide)
  refine (cap hr).trans ?_
  unfold Tests
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  decide

theorem line_two {v : ι → Space p 4} {z : Fin 2 → Space p 4}
    (hv : Hollow p v) (h : InHull v z) : Fintype.card ι ≤ 2 := by
  obtain ⟨k,hk⟩ := h.project hv (by decide) (by decide)
  obtain ⟨l,hl⟩ := (h.drop k).project hk (by decide) (by decide)
  obtain ⟨_,hr⟩ := ((h.drop k).drop l).project hl (by decide) (by decide)
  refine (cap hr).trans ?_
  unfold Tests
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  decide

assert_kernel_only plane_four
assert_kernel_only line_two
end Zakharov.Lattice
