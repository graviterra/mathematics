import TetraStereo.Combinatorics.QuarticDim
import TetraStereo.Combinatorics.QuarticFlat
import TetraStereo.Combinatorics.QuarticPoint

/-! # Interpolation after adjoining three sites to a hollow four-dimensional array -/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {z : Fin 3 → Space p 4}

theorem three_lines (hv : Hollow p v) (z : Fin 3 → Space p 4) (x y : Space p 4) :
    (univ.filter fun t => ∃ a : ZMod p,
      ∀ l, Sum.elim v z t l - x l = a * (y l - x l)).card ≤ 5 := by
  let S := univ.filter fun i => ∃ a : ZMod p, ∀ l, v i l - x l = a * (y l - x l)
  have ho : Hollow p (fun i : ↥S => v i.val) :=
    fun a ha i j => Subtype.ext (hv (fun t => (a t).val) ha i j)
  have hh : InHull (fun i : ↥S => v i.val) (![x,y] : Fin 2 → Space p 4) := by
    intro i u hu
    have hx : testAffine u x = 0 := hu 0
    have hy : testAffine u y = 0 := hu 1
    obtain ⟨a,ha⟩ := (mem_filter.mp i.property).2
    have e (l) : u (some l) * v i.val l - u (some l) * x l =
        a * (u (some l) * y l - u (some l) * x l) := by
      rw [←mul_sub,ha,←mul_sub,mul_left_comm]
    have g := sum_congr (s₁:=univ) rfl (fun l _ => e l)
    simp only [sum_sub_distrib,←mul_sum] at g
    unfold testAffine at hx hy ⊢
    linear_combination g + (1-a) * hx + a * hy
  have hs : S.card ≤ 2 := by simpa using line_two ho hh
  let U := S.image (Sum.inl : ι → ι ⊕ Fin 3)
  let V := univ.image (Sum.inr : Fin 3 → ι ⊕ Fin 3)
  refine le_trans (card_le_card (t:=U ∪ V) ?_) ((card_union_le _ _).trans ?_)
  · rintro (i|j) ht
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
        ⟨mem_univ i,(mem_filter.mp ht).2⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  · have hu : U.card ≤ S.card := card_image_le
    have hw : V.card ≤ 3 := card_image_le.trans (by simp)
    omega

theorem quartic_triple (hv : Hollow p v) (inj : Function.Injective (Sum.elim v z))
    {w : ι ⊕ Fin 3 → ZMod p} (kill : Kills (Sum.elim v z) w 5) :
    ∀ i, w i = 0 := by
  let S := univ.filter fun i => w (Sum.inl i) ≠ 0
  let v' (i : ↥S) := v i.val
  have hv' : Hollow p v' :=
    fun a ha i j => Subtype.ext (hv (fun t => (a t).val) ha i j)
  have plane : InHull v' z :=
    fun i => quartic_flat hv kill i.val (mem_filter.mp i.property).2
  have size : Fintype.card (↥S ⊕ Fin 3) ≤ 7 := by
    rw [Fintype.card_sum,Fintype.card_fin]
    have := plane_four hv' plane
    omega
  let e : ↥S ⊕ Fin 3 → ι ⊕ Fin 3 := Sum.map Subtype.val id
  have hinj : Function.Injective (Sum.elim v' z) := by
    intro i j hij
    have h (k) : Sum.elim v' z k = Sum.elim v z (e k) := by cases k <;> rfl
    rw [h,h] at hij
    have := inj hij
    cases i <;> cases j <;> simp [e] at this ⊢ <;> assumption
  have van (i) (hi : i ∉ S) : w (Sum.inl i) = 0 := by simpa [S] using hi
  have hw : Kills (Sum.elim v' z) (w ∘ e) 5 := by
    intro l hl
    let f (i) := w (Sum.inl i) * mon l (v i)
    have eq : ∑ i : ↥S, f i.val = ∑ i, f i :=
      (sum_attach S f).trans (sum_subset (subset_univ S) fun i _ hi => by simp [f,van i hi])
    have h := kill l hl
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at h ⊢
    change (∑ i : ↥S, f i.val) + ∑ j, w (.inr j) * mon l (z j) = 0
    rw [eq]
    exact h
  have zero := quartic_point hinj size (fun i j _ =>
    three_lines hv' z (Sum.elim v' z i) (Sum.elim v' z j)) hw
  rintro (i|j)
  · by_cases hi : i ∈ S
    · exact zero (.inl ⟨i,hi⟩)
    exact van i hi
  · exact zero (.inr j)

assert_kernel_only three_lines
assert_kernel_only quartic_triple
#print axioms Zakharov.Lattice.quartic_triple
end Zakharov.Lattice
