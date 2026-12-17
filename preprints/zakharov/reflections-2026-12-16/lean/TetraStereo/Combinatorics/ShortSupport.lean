import TetraStereo.Combinatorics.ShortSource
import TetraStereo.Combinatorics.ShortDrop
import TetraStereo.Combinatorics.ShortParity

/-!
# The supports that a bounded test must send to its children

Every surviving mixed list lies in a maximal support. At a terminal
node the occupied columns on such a support lose rank over any field.
-/

namespace Zakharov.Short
open Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n t : ℕ} {A : Matrix (Fin (t+1)) ι ℤ}

def supported (A : Matrix (Fin (t+1)) ι ℤ) (S : Finset ι) : Prop :=
  ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ integral A w ∧
    ∀ i, 0 < w i ↔ i ∈ S

def child (A : Matrix (Fin (t+1)) ι ℤ) (S : Finset ι) : Prop :=
  Nontrivial (↥S) ∧ supported A S ∧ ∀ T, supported A T → S ⊆ T → T = S

theorem descend {w : ι → ℝ} (hn : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hi : integral A w) {J : Type} (f : J → ι) (mixed : ∃ i j, f i ≠ f j)
    (h : ∀ i, 0 < w i ↔ ∃ j, f j = i) :
    ∃ S : Subtype (child A), ∀ j, f j ∈ S.val := by
  let U := univ.filter fun i => 0 < w i
  have hu : supported A U := ⟨w,hn,hm,hi,by simp [U]⟩
  let C := univ.filter fun S : Finset ι => supported A S ∧ U ⊆ S
  have hc : U ∈ C := mem_filter.mpr ⟨mem_univ _,hu,Subset.rfl⟩
  obtain ⟨S,hS,hs⟩ := exists_max_image C Finset.card ⟨U,hc⟩
  obtain ⟨ha,hb⟩ := (mem_filter.mp hS).2
  have hf (j : J) : f j ∈ S := hb (mem_filter.mpr ⟨mem_univ _,(h _).mpr ⟨j,rfl⟩⟩)
  refine ⟨⟨S,?_,ha,?_⟩,hf⟩
  · obtain ⟨i,j,hij⟩ := mixed
    exact ⟨⟨⟨_,hf i⟩,⟨_,hf j⟩,fun e => hij (congrArg Subtype.val e)⟩⟩
  · intro T ht sub
    exact (eq_of_subset_of_card_le sub
      (hs T (mem_filter.mpr ⟨mem_univ _,ht,hb.trans sub⟩))).symm

theorem integral_of_equal {u w : ι → ℝ} (hw : integral A w)
    (e : (A.map (Int.castRingHom ℝ)).mulVec u = (A.map (Int.castRingHom ℝ)).mulVec w) :
    integral A u := by
  intro r hr
  have he : (fun j => (r j : ℝ)) ⬝ᵥ u = (fun j => (r j : ℝ)) ⬝ᵥ w := by
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (real_span A r hr)
    rw [← hc, sum_dotProduct, sum_dotProduct]
    apply sum_congr rfl
    intro i _
    rw [smul_dotProduct, smul_dotProduct]
    exact congrArg (fun z => c i • z) (congrFun e i)
  rw [dotProduct_comm, dotProduct_comm _ w] at he
  rw [show ∑ i, u i * (r i : ℝ) = ∑ i, w i * (r i : ℝ) from he]
  exact hw r hr

theorem child_drop {K : Type} [Field K] (ha : Rows n A) (ht : terminal A)
    (S : Subtype (child A)) :
    ¬LinearIndependent K ((A.map (Int.castRingHom K)).submatrix id
      (fun j : ↥S.val => j.val)).row := by
  obtain ⟨w,hn,hm,hi,hpos⟩ := S.property.2.1
  refine ShortDrop.dependent_on A w ⟨0,ha.one⟩ hn hm ?_ _ (fun j => (hpos _).mpr j.property)
  rintro ⟨u,hp,hu,e⟩
  exact ht ⟨u,hp,hu,integral_of_equal hi e⟩

theorem distinct_children (S T : Subtype (child A)) (ne : S ≠ T)
    {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (mu : ∑ i, u i = 1) (mv : ∑ i, v i = 1)
    (su : ∀ i, 0 < u i ↔ i ∈ S.val) (sv : ∀ i, 0 < v i ↔ i ∈ T.val) :
    ¬ integral A (fun i => (u i + v i)/2) := by
  intro hi
  have h : supported A (S.val ∪ T.val) := by
    refine ⟨_,fun i => div_nonneg (add_nonneg (hu i) (hv i)) (by norm_num),?_,hi,?_⟩
    · rw [← sum_div, sum_add_distrib,mu,mv]; norm_num
    · intro i
      rw [mem_union, ← su, ← sv]
      change 0 < (u i + v i)/2 ↔ _
      constructor
      · contrapose!
        intro h
        linarith [h.1,h.2]
      · rintro (h|h) <;> linarith [hu i,hv i]
  exact ne (Subtype.ext ((S.property.2.2 _ h subset_union_left).symm.trans
    (T.property.2.2 _ h subset_union_right)))

theorem child_count (ha : Rows n A) : Fintype.card (Subtype (child A)) ≤ 2^t := by
  choose w hw hm hi hs using fun S : Subtype (child A) => S.property.2.1
  apply ShortParity.bound A ha.one w hm hi
  intro j k ne
  have hx := distinct_children j k ne (hw j) (hw k) (hm j) (hm k) (hs j) (hs k)
  unfold integral at hx
  push Not at hx
  obtain ⟨r,hr,hne⟩ := hx
  exact ⟨r,hr,fun ⟨v,hv⟩ => hne v hv⟩

assert_kernel_only child_drop
assert_kernel_only distinct_children
assert_kernel_only descend
assert_kernel_only child_count
end Zakharov.Short
