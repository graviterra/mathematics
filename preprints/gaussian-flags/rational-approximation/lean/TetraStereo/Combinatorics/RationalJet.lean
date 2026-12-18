import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translation of rational evaluation flags

Translation by one sends even sample points to odd ones. Any two disjoint
sample lists give maximally separated spans by Vandermonde interpolation.
Translation by two moves the head of the even list by exactly one place.
The map also respects the opposite moment filtration.
-/
namespace Graviterra.RationalJet
noncomputable section
open Module Finset

abbrev V (N : ℕ) := Fin N → ℚ
def v (N t : ℕ) : V N := fun i => (t : ℚ) ^ (i : ℕ)
def samples (N : ℕ) (S : Finset ℕ) := Submodule.span ℚ (v N '' (S : Set ℕ))

def trunc {N k : ℕ} (h : k ≤ N) : V N →ₗ[ℚ] V k where
  toFun f i := f (i.castLE h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem samples_mono (N : ℕ) {S T : Finset ℕ} (h : S ⊆ T) :
    samples N S ≤ samples N T :=
  Submodule.span_mono (Set.image_mono (show (S : Set ℕ) ⊆ T from h))

theorem samples_union (N : ℕ) (S T : Finset ℕ) :
    samples N (S ∪ T) = samples N S ⊔ samples N T := by
  simp only [samples,Finset.coe_union,Set.image_union,Submodule.span_union]

theorem samples_trunc {N k : ℕ} (h : k ≤ N) (S : Finset ℕ) :
    (samples N S).map (trunc h) = samples k S := by
  unfold samples
  rw [Submodule.map_span,Set.image_image]
  rfl

theorem samples_dim_of_le (N : ℕ) (S : Finset ℕ) (h : S.card ≤ N) :
    finrank ℚ (samples N S) = S.card := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f := fun i : Fin S.card => v N (e i)
  have eq : samples N S = Submodule.span ℚ (Set.range f) := by
    unfold samples
    congr 1
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨e.symm ⟨i,hi⟩, by simp [f]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,(e i).property,rfl⟩
  have inj : Function.Injective (fun i => ((e i : ℕ) : ℚ)) := by
    exact Nat.cast_injective.comp (Subtype.val_injective.comp e.injective)
  have li : LinearIndependent ℚ f := by
    apply LinearIndependent.of_comp (trunc h)
    exact Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  rw [eq,finrank_span_eq_card li,Fintype.card_fin]

theorem samples_dim (N : ℕ) (S : Finset ℕ) :
    finrank ℚ (samples N S) = min S.card N := by
  rcases le_total S.card N with h | h
  · rw [min_eq_left h,samples_dim_of_le N S h]
  obtain ⟨T,ht,he⟩ := Finset.exists_subset_card_eq h
  rw [min_eq_right h]
  refine le_antisymm ?_ ?_
  · simpa [V] using Submodule.finrank_le (samples N S)
  · have l := Submodule.finrank_mono (samples_mono N ht)
    rwa [samples_dim_of_le N T he.le,he] at l

def shift (N : ℕ) : V N →ₗ[ℚ] V N where
  toFun f i := ∑ j : Fin N, f j * ((i.val.choose j.val : ℕ) : ℚ)
  map_add' f g := by ext i; simp [add_mul, sum_add_distrib]
  map_smul' a f := by ext i; simp [mul_assoc, mul_sum]

theorem shift_v (N t : ℕ) : shift N (v N t) = v N (t+1) := by
  ext i
  let F (j : ℕ) := (t : ℚ)^j * (i.val.choose j : ℚ)
  change (∑ j : Fin N, F j.val) = (((t+1 : ℕ) : ℚ) ^ i.val)
  rw [Fin.sum_univ_eq_sum_range F, Nat.cast_add,Nat.cast_one, add_pow]
  simp only [one_pow,mul_one]
  symm
  refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
  intro j _ hj
  rw [Finset.mem_range] at hj
  simp [Nat.choose_eq_zero_of_lt (show i.val < j by omega)]

theorem shift_samples (N : ℕ) (S : Finset ℕ) :
    (samples N S).map (shift N) = samples N (S.image (· + 1)) := by
  unfold samples
  rw [Submodule.map_span, Finset.coe_image, Set.image_image, Set.image_image]
  simp only [shift_v]


def labels (m a k : ℕ) := (Finset.range k).image (fun i => m*i + a)
def head (N m a k : ℕ) : Submodule ℚ (V N) := samples N (labels m a k)
def tail {N k : ℕ} (h : k ≤ N) : Submodule ℚ (V N) := LinearMap.ker (trunc h)

theorem labels_card {m : ℕ} (hm : 0 < m) (a k : ℕ) : (labels m a k).card = k := by
  unfold labels
  rw [card_image_of_injective,card_range]
  exact fun _ _ he => Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel he)

theorem head_dim {m : ℕ} (hm : 0 < m) (N a k : ℕ) :
    finrank ℚ (head N m a k) = min k N := by
  rw [head,samples_dim, labels_card hm]

theorem heads (N m a : ℕ) : Monotone (head N m a) :=
  fun _ _ h => samples_mono _ (Finset.image_subset_image (range_mono h))

theorem head_full {m : ℕ} (hm : 0 < m) (N a : ℕ) : head N m a N = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  simp [V,head_dim hm]

theorem shift_head (N m a k : ℕ) :
    (head N m a k).map (shift N) = head N m (a+1) k := by
  rw [head,shift_samples,head,labels,labels,Finset.image_image]
  simp only [Function.comp_def,add_assoc]

theorem shift_bijective (N : ℕ) : Function.Bijective (shift N) := by
  have e := shift_head N 1 0 N
  rw [head_full one_pos,head_full one_pos,← LinearMap.range_eq_map] at e
  have h := LinearMap.range_eq_top.mp e
  exact ⟨LinearMap.injective_iff_surjective.mpr h,h⟩

theorem shift_trunc {N k : ℕ} (h : k ≤ N) (x : V N) :
    trunc h (shift N x) = shift k (trunc h x) := by
  ext i
  let F := fun j : ℕ => (if hj : j < N then x ⟨j,hj⟩ else 0) * (i.val.choose j : ℚ)
  suffices (∑ j : Fin N, F j.val) = ∑ j : Fin k, F j.val by
    simp only [F,Fin.isLt,dif_pos,show ∀ j : Fin k, j.val < N from fun j => j.isLt.trans_le h] at this
    exact this
  rw [Fin.sum_univ_eq_sum_range F,Fin.sum_univ_eq_sum_range F]
  symm
  refine Finset.sum_subset (Finset.range_mono h) ?_
  intro j _ hj
  rw [Finset.mem_range] at hj
  simp [F,Nat.choose_eq_zero_of_lt (i.isLt.trans_le (le_of_not_gt hj))]

theorem shift_tail {N k : ℕ} (h : k ≤ N) : (tail h).map (shift N) = tail h := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change trunc h x = 0 at hx
    change trunc h (shift N x) = 0
    rw [shift_trunc,hx,map_zero]
  · intro hy
    obtain ⟨x,rfl⟩ := (shift_bijective N).2 y
    change trunc h (shift N x) = 0 at hy
    rw [shift_trunc] at hy
    exact ⟨x,(shift_bijective k).1 (hy.trans (map_zero _).symm),rfl⟩

theorem head_tail {N k m : ℕ} (hm : 0 < m) (h : k ≤ N) (a : ℕ) :
    IsCompl (head N m a k) (tail h) := by
  have ht : (head N m a k).map (trunc h) = ⊤ := by
    rw [head,samples_trunc]
    exact head_full hm k a
  have hr : LinearMap.range (trunc h) = ⊤ := top_unique (ht.ge.trans LinearMap.map_le_range)
  have hu : head N m a k ⊔ tail h = ⊤ := (LinearMap.map_eq_top_iff hr).mp ht
  have htr := LinearMap.finrank_range_add_finrank_ker (trunc h)
  rw [hr] at htr
  have e := Submodule.finrank_sup_add_finrank_inf_eq (head N m a k) (tail h)
  rw [hu,head_dim hm,min_eq_left h] at e
  have hk : k + finrank ℚ (tail h) = finrank ℚ (V N) := by simpa [V,tail] using htr
  rw [hk] at e
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by simpa using e)),
    codisjoint_iff.mpr hu⟩


theorem shift_pow_v (N t r : ℕ) :
    (shift N ^ r) (v N t) = v N (t+r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply,ih,shift_v,Nat.add_assoc]

theorem shift_pow_head (N m a k r : ℕ) :
    (head N m a k).map (shift N ^ r) = head N m (a+r) k := by
  induction r with
  | zero => exact Submodule.map_id _
  | succ r ih =>
    rw [pow_succ',Module.End.mul_eq_comp,Submodule.map_comp,ih,shift_head,Nat.add_assoc]

theorem distinct_classes {m a b : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b) (k l : ℕ) :
    Disjoint (labels m a k) (labels m b l) := by
  apply Finset.disjoint_left.mpr
  intro x h k'
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp k'
  have e := congrArg (· % m) he
  apply hne
  simpa [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using e.symm

theorem opposition {N m a b k l : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b)
    (hk : k ≤ N) (hl : l ≤ N) :
    finrank ℚ ↥(head N m a k ⊓ head N m b l) = k+l-N := by
  have hm := Nat.zero_lt_of_lt ha
  have e := Submodule.finrank_sup_add_finrank_inf_eq (head N m a k) (head N m b l)
  rw [head_dim hm,head_dim hm,min_eq_left hk,min_eq_left hl] at e
  have hs : finrank ℚ ↥(head N m a k ⊔ head N m b l) = min (k+l) N := by
    rw [head,head,←samples_union,samples_dim,card_union_of_disjoint
      (distinct_classes ha hb hne k l),labels_card hm,labels_card hm]
  omega

theorem return_union (m k : ℕ) (hk : 0 < k) :
    labels m 0 k ∪ labels m m k = labels m 0 (k+1) := by
  ext t
  simp only [labels,mem_union,mem_image,mem_range,Nat.add_zero]
  constructor
  · rintro (⟨i,h,rfl⟩ | ⟨i,h,rfl⟩)
    · exact ⟨i,by omega,rfl⟩
    · exact ⟨i+1,by omega,Nat.mul_succ _ _⟩
  · rintro ⟨i,h,rfl⟩
    cases i with
    | zero => exact Or.inl ⟨0,hk,rfl⟩
    | succ i => exact Or.inr ⟨i,by omega,(Nat.mul_succ _ _).symm⟩

/-- Every proper nonempty cut has directed rank loss one on return. -/
theorem return_loss {m k N : ℕ} (hm : 0 < m) (hk : 0 < k) (h : k < N) :
    finrank ℚ ↥(head N m 0 k ⊓ (head N m 0 k).map (shift N ^ m)) + 1 = k := by
  rw [shift_pow_head,zero_add]
  have e := Submodule.finrank_sup_add_finrank_inf_eq (head N m 0 k) (head N m m k)
  rw [head_dim hm,head_dim hm,min_eq_left h.le] at e
  have hs : finrank ℚ ↥(head N m 0 k ⊔ head N m m k) = k+1 := by
    rw [head,head,←samples_union,return_union _ _ hk,samples_dim,labels_card hm,min_eq_left h]
  omega

/-- The return is a large operator despite its small effect on all the cuts. -/
theorem large_return (N : ℕ) {m : ℕ} (hm : 0 < m) :
    N ≤ finrank ℚ (LinearMap.range ((shift N)^m - 1)) + 1 := by
  let A := LinearMap.range ((shift N)^m - 1)
  let B := head N m 0 1
  have h (i : ℕ) : v N (m*i) ∈ A ⊔ B := by
    induction i with
    | zero =>
      apply (show B ≤ A ⊔ B from le_sup_right)
      apply Submodule.subset_span
      exact ⟨_,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr one_pos,rfl⟩,rfl⟩
    | succ i ih =>
      have he : v N (m*i+m) - v N (m*i) ∈ A := by
        refine ⟨v N (m*i),?_⟩
        rw [LinearMap.sub_apply,shift_pow_v]
        rfl
      rw [Nat.mul_succ]
      exact (Submodule.sub_mem_iff_left _ ih).mp ((show A ≤ A ⊔ B from le_sup_left) he)
  have hs : A ⊔ B = ⊤ := by
    apply top_unique
    rw [← head_full hm N 0]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hj,rfl⟩
    change x ∈ (Finset.range N).image (fun i => m*i+0) at hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact h i
  have e := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hs,finrank_top] at e
  have he : finrank ℚ (V N) = N := by simp [V]
  have hb : finrank ℚ B = min 1 N := head_dim hm N 0 1
  change N ≤ finrank ℚ A + 1
  omega

#print axioms shift_bijective
#print axioms shift_tail
#print axioms head_tail
#print axioms opposition
#print axioms return_loss
#print axioms large_return
end
end Graviterra.RationalJet
