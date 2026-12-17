import TetraStereo.Combinatorics.TernaryTight

/-! # Endpoint choices fill a prime coordinate

Each nonconstant two-point choice enlarges any nonempty partial
sumset until the entire field is reached.
-/
namespace Zakharov.Lattice.Ternary
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} {p d : ℕ} [Fact p.Prime]

theorem translate_full (S : Finset (ZMod p)) (init : 0 ∈ S)
    {t : ZMod p} (ne : t ≠ 0) (shift : ∀ x ∈ S, t + x ∈ S) :
    S = univ := by
  have step (n : ℕ) : (n : ZMod p) * t ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact shift _ ih
  apply eq_univ_of_forall
  intro z
  have h := step (z/t).val
  rwa [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ne] at h

noncomputable def options (f : ι → ZMod p) (S : Finset ι) :=
  univ.filter fun z => ∃ A ⊆ S, ∑ i ∈ A, f i = z

theorem options_size (f : ι → ZMod p) (nf : ∀ i, f i ≠ 0) (S : Finset ι) :
    min p (S.card + 1) ≤ (options f S).card := by
  induction S using Finset.induction_on with
  | empty =>
    have m : 0 ∈ options f ∅ := mem_filter.mpr ⟨mem_univ _,∅,Subset.rfl,sum_empty⟩
    simpa using le_trans (min_le_right p 1) (card_pos.mpr (show (options f ∅).Nonempty from ⟨_,m⟩))
  | @insert i S ni ih =>
    have sub : options f S ⊆ options f (insert i S) := by
      intro z hz
      obtain ⟨_,A,h,e⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_univ _,A,h.trans (subset_insert _ _),e⟩
    by_cases eq : options f S = options f (insert i S)
    · have full : options f S = univ := by
        refine translate_full _ (mem_filter.mpr ⟨mem_univ _,∅,empty_subset _,sum_empty⟩) (nf i) ?_
        intro x hx
        obtain ⟨_,A,as,e⟩ := mem_filter.mp hx
        rw [eq]
        exact mem_filter.mpr ⟨mem_univ _,insert i A,insert_subset_insert i as,
          by rw [sum_insert (fun m => ni (as m)),e]⟩
      rw [←eq,full,card_univ,ZMod.card]
      exact min_le_left _ _
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    rw [card_insert_of_notMem ni]
    omega

theorem endpoint_choices (f : Fin p → Bool → ZMod p) (nf : ∀ i, f i true ≠ f i false) :
    ∃ g : Fin p → Bool, ∑ i, f i (g i) = 0 := by
  let diff (i) := f i true - f i false
  have b := options_size diff (fun i => sub_ne_zero.mpr (nf i)) univ
  have all : options diff univ = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,ZMod.card]
    rw [card_univ,Fintype.card_fin] at b
    omega
  have m : -(∑ i, f i false) ∈ options diff univ := all.symm ▸ mem_univ _
  obtain ⟨_,A,_,e⟩ := mem_filter.mp m
  let g (i : Fin p) := decide (i ∈ A)
  have eq (i) : f i (g i) = f i false + if i ∈ A then diff i else 0 := by
    by_cases hi : i ∈ A <;> simp [g,hi,diff]
  refine ⟨g,?_⟩
  simp_rw [eq]
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,e,add_neg_cancel]

assert_kernel_only translate_full
assert_kernel_only options_size
assert_kernel_only endpoint_choices
end Zakharov.Lattice.Ternary
