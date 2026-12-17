import TetraStereo.Combinatorics.LatticeFlat
import TetraStereo.Combinatorics.ShortMinors

/-! # Five affine tests on a four-dimensional layer

Any collection of more than eleven labels in a hollow four-dimensional
array contains an affine frame. An affine relation supported only on the
chosen frame must vanish.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] {v : ι → Space p 4}

def layer_read (u : Option (Fin 4) → ZMod p) (x : Space p 4) : ZMod p :=
  u none + ∑ j, u (some j) * x j

omit [Fintype ι] in
theorem layer_cap (hv : Hollow p v) (S : Finset ι)
    {u : Option (Fin 4) → ZMod p} (nu : u ≠ 0)
    (zero : ∀ i ∈ S, layer_read u (v i) = 0) : S.card ≤ 11 := by
  by_cases small : S.card = 0
  · omega
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero small)
  obtain ⟨k,hk⟩ : ∃ j, u (some j) ≠ 0 := by
    by_contra! hs
    apply nu
    funext j
    cases j with
    | some j => exact hs j
    | none => simpa [layer_read,hs] using zero i hi
  have hr : Hollow p (fun i : ↥S => fun j : Fin 3 => v i.val (k.succAbove j)) := by
    intro a ha s t
    apply Subtype.ext
    apply hv (fun m => (a m).val) _ s t
    have ht (l : Fin 3) : ∑ m, v (a m).val (k.succAbove l) = 0 := by
      simpa only [sum_apply,Pi.zero_apply] using congrFun ha l
    have he (m) : ∑ j, u (some j) * v (a m).val j = -u none := by
      exact eq_neg_of_add_eq_zero_right (zero _ (a m).property)
    have hz : ∑ j, u (some j) * (∑ m, v (a m).val j) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      simp [he,nsmul_eq_mul]
    rw [Fin.sum_univ_succAbove _ k] at hz
    simp only [ht,mul_zero,sum_const_zero,add_zero] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_left hk
    funext l
    simp only [sum_apply,Pi.zero_apply]
    by_cases e : l = k
    · exact e.symm ▸ hzero
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    exact ht j
  have h := cap hr
  rw [Fintype.card_coe] at h
  refine h.trans ?_
  unfold Tests
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  decide

theorem layer_frame (hv : Hollow p v) (S : Finset ι) (hs : 11 < S.card) :
    ∃ A ⊆ S, A.card = 5 ∧
      ∀ w : ι → ZMod p, Kills v w 2 → (∀ i, i ∉ A → w i = 0) → ∀ i, w i = 0 := by
  let M : Matrix (Option (Fin 4)) ↥S (ZMod p) :=
    Matrix.of fun j i => j.elim 1 (v i.val)
  have indep : LinearIndependent (ZMod p) M.row := by
    rw [Fintype.linearIndependent_iff]
    intro u h j
    have hu : u = 0 := by
      by_contra ne
      apply hs.not_ge
      apply layer_cap hv S ne
      intro i hi
      simpa [M,Matrix.row,Fintype.sum_option,layer_read,sum_apply] using
        congrFun h (⟨i,hi⟩ : ↥S)
    rw [hu]; rfl
  obtain ⟨c,inj,hc⟩ := ShortMinors.exists_minor M indep
  let a := fun j => (c j).val
  have ia : Function.Injective a := fun _ _ e => inj (Subtype.ext e)
  let A := univ.image a
  refine ⟨A,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (c j).property
  · simp [A,card_image_of_injective _ ia]
  intro w kw wz i
  have col := Matrix.linearIndependent_cols_of_det_ne_zero hc
  have hw : ∀ j, w (a j) = 0 := by
    apply (Fintype.linearIndependent_iff.mp col) (fun j => w (a j))
    funext k
    let f (i) := w i * k.elim (1 : ZMod p) (v i)
    have tot : ∑ j, f (a j) = ∑ i, f i := by
      rw [←sum_image ia.injOn]
      exact sum_subset (subset_univ A) fun i _ hi => by simp [f,wz _ hi]
    simp only [sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    change ∑ j, f (a j) = 0
    rw [tot]
    cases k with
    | none => simpa [mon,f] using kw [] (by simp)
    | some k => simpa [mon,f] using kw [k] (by simp)
  by_cases hi : i ∈ A
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hw j
  exact wz i hi

assert_kernel_only layer_cap
assert_kernel_only layer_frame
end Zakharov.Lattice
