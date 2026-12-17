import TetraStereo.Combinatorics.QuarticTriple

/-! # Independence with at most two additional labels in four dimensions

The weights on original vertices are confined to the line spanned by
the marked points. With at most two original vertices on this line,
there are at most four remaining points altogether.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {z : κ → Space p 4} {w : ι ⊕ κ → ZMod p}

private theorem pair_flat [Nonempty κ] (hv : Hollow p v) (size : Fintype.card κ ≤ 2)
    (kill : Kills (Sum.elim v z) w 5) (i : ι) (nz : w (.inl i) ≠ 0)
    (u : Option (Fin 4) → ZMod p) (hz : ∀ y, layer_read u (z y) = 0) :
    layer_read u (v i) = 0 := by
  have mul (t : Option (Fin 4) → ZMod p) (ht : ∀ y, layer_read t (z y) = 0) :
      Kills v (fun a => w (.inl a) * layer_read t (v a)) 4 := by
    intro l hl
    simpa [Fintype.sum_sum_type,ht] using quartic_product kill t l hl
  by_contra ne
  have pivot := mul_ne_zero nz ne
  have full (a : ι) : w (.inl a) ≠ 0 := by
    intro h
    exact pivot (unique_zero hv (mul u hz) (a := a) (by simp [h]) i)
  let e : κ ↪ Fin 3 := (Fintype.equivFin κ).toEmbedding.trans (Fin.castLEEmb (by omega))
  obtain ⟨t,nt,zero⟩ := four_zero_form
    (fun a : Option (Fin 3) => a.elim (v i) (z ∘ Function.invFun e)) univ (by simp)
  have htz (y) : layer_read t (z y) = 0 := by
    have a : layer_read t (z (Function.invFun e (e y))) = 0 := zero (some (e y)) (mem_univ _)
    rwa [Function.leftInverse_invFun e.injective y] at a
  have hti : layer_read t (v i) = 0 := zero none (mem_univ _)
  apply nt
  refine cubic_spans hv (mul u hz) i pivot ?_
  intro a
  exact (mul_eq_zero.mp (unique_zero hv (mul t htz) (a := i) (by simp [hti]) a)).resolve_left
    (full a)

theorem quartic_two_marks (hv : Hollow p v) (size : Fintype.card κ ≤ 2)
    (inj : Function.Injective (Sum.elim v z)) (kill : Kills (Sum.elim v z) w 5)
    (t : κ) : w (.inr t) = 0 := by
  letI : Nonempty κ := ⟨t⟩
  let S := univ.filter fun i => w (Sum.inl i) ≠ 0
  let v' (i : ↥S) := v i.val
  have hv' : Hollow p v' :=
    fun a ha i j => Subtype.ext (hv (fun t => (a t).val) ha i j)
  let f : κ ↪ Fin 2 := (Fintype.equivFin κ).toEmbedding.trans (Fin.castLEEmb size)
  have line : InHull v' (z ∘ Function.invFun f) := by
    intro i u hu
    refine pair_flat hv size kill i.val (mem_filter.mp i.property).2 u ?_
    intro j
    have h : testAffine u (z (Function.invFun f (f j))) = 0 := hu (f j)
    rw [Function.leftInverse_invFun f.injective j] at h
    exact h
  have count : Fintype.card (↥S ⊕ κ) ≤ 4 := by
    rw [Fintype.card_sum]
    have := line_two hv' line
    omega
  let e : ↥S ⊕ κ → ι ⊕ κ := Sum.map Subtype.val id
  have hinj : Function.Injective (Sum.elim v' z) := by
    intro i j hij
    have h (k) : Sum.elim v' z k = Sum.elim v z (e k) := by cases k <;> rfl
    rw [h,h] at hij
    have := inj hij
    cases i <;> cases j <;> simp [e] at this ⊢ <;> assumption
  have van (i) (hi : i ∉ S) : w (Sum.inl i) = 0 := by simpa [S] using hi
  have hw : Kills (Sum.elim v' z) (w ∘ e) 5 := by
    intro l hl
    let g (i) := w (Sum.inl i) * mon l (v i)
    have eq : ∑ i : ↥S, g i.val = ∑ i, g i :=
      (sum_attach S g).trans (sum_subset (subset_univ S) fun i _ hi => by simp [g,van i hi])
    have h := kill l hl
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at h ⊢
    change (∑ i : ↥S, g i.val) + ∑ j, w (.inr j) * mon l (z j) = 0
    rw [eq]
    exact h
  exact quartic_point hinj (by omega) (fun _ _ _ =>
    (card_filter_le _ _).trans (by rw [card_univ]; omega)) hw (.inr t)

assert_kernel_only quartic_two_marks
#print axioms Zakharov.Lattice.quartic_two_marks
end Zakharov.Lattice
