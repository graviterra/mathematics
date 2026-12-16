import TetraStereo.Combinatorics.ShortFinite

/-!
# A finite collection of systems of bilinear equations

A row is a finite list of prescribed integer values on selected labels.
The common point coordinates are unknowns, and each row gets a separate
affine form. Constant rows can be removed. No inequations are needed.
-/

namespace Zakharov.Short
open Finset
open scoped Classical

abbrev Sheet (L : Type) := Finset (Finset (L × ℤ))

variable {ι L : Type} [Fintype ι] {n d k : ℕ} {K : Type} [Field K]

def matchesRow (X : L → Fin d → K) (R : Finset (L × ℤ)) : Prop :=
  ∃ c : K, ∃ u : Fin d → K, ∀ y ∈ R, (y.2 : K) = c + ∑ j, u j * X y.1 j

def matchesSheet (X : L → Fin d → K) (D : Sheet L) : Prop :=
  ∀ R ∈ D, matchesRow X R

noncomputable def encode (f : ι → L) (r : ι → ℤ) : Finset (L × ℤ) :=
  univ.image (fun i => (f i,r i))

theorem match_encode (X : L → Fin d → K) (f : ι → L) (r : ι → ℤ) :
    matchesRow X (encode f r) ↔ affine (X ∘ f) r := by
  simp [matchesRow,encode,affine]

noncomputable def Tree.sheet : {k : ℕ} → {ι : Type} → [Fintype ι] →
    Tree n k ι → (ι → L) → Sheet L
  | _, _, _, @Tree.node _ _ t _ _ A _ _ _ below, f =>
    (univ.image fun i : Fin t => encode f (A.row i.succ)) ∪
    univ.biUnion fun S : Subtype (child A) => (below S).sheet (fun j => f j.val)

theorem Tree.sheet_iff (T : Tree n k ι) (X : L → Fin d → K) (f : ι → L) :
    matchesSheet X (T.sheet f) ↔ T.fits (X ∘ f) := by
  induction T with
  | @node k t ι _ A ht ha _ below ih =>
    rw [Tree.fits,Tree.sheet]
    constructor
    · intro h
      constructor
      · intro i
        cases i using Fin.cases with
        | zero =>
          have h0 : A.row 0 = fun _ => 1 := funext ha.one
          rw [h0]
          exact affine_one _
        | succ i =>
          exact (match_encode _ _ _).mp
            (h _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
      · intro S
        apply (ih S (fun j => f j.val)).mp
        exact fun R hr => h R (mem_union_right _
          (mem_biUnion.mpr ⟨S,mem_univ _,hr⟩))
    · rintro ⟨h,g⟩ R hr
      rcases mem_union.mp hr with hr|hr
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hr
        exact (match_encode _ _ _).mpr (h i.succ)
      · obtain ⟨S,_,hS⟩ := mem_biUnion.mp hr
        exact (ih S (fun j => f j.val)).mpr (g S) R hS

def rowBudget : ℕ → ℕ
  | 0 => 0
  | j+1 => j+1 + 2^(j+1)*rowBudget j

theorem Tree.sheet_card (T : Tree n k ι) (f : ι → L) : (T.sheet f).card ≤ rowBudget k := by
  induction T with
  | @node k t ι _ A ht ha _ below ih =>
    rw [Tree.sheet,rowBudget]
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · exact card_image_le.trans (by simpa using ht)
    · apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _ : Subtype (child A), rowBudget k :=
          sum_le_sum fun i _ => ih i _
        _ = Fintype.card (Subtype (child A)) * rowBudget k := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ ((child_count ha).trans
          (Nat.pow_le_pow_right (by decide) ht))

theorem Tree.entry_bound (T : Tree n k ι) (f : ι → L) (hn : 0 < n)
    (hι : Fintype.card ι ≤ n) {b : ℕ} (hb : k ≤ b+1) :
    ∀ R ∈ T.sheet f, R.card ≤ n ∧ ∀ y ∈ R, y.2.natAbs ≤ cap n b := by
  induction T with
  | @node k t ι _ A ht ha _ below ih =>
    rw [Tree.sheet]
    intro R hR
    rcases mem_union.mp hR with hr|hr
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hr
      refine ⟨card_image_le.trans (by simpa using hι),?_⟩
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact (ha.small i j).trans (box_mono le_rfl (cost_mono hn (by omega)))
    · obtain ⟨S,_,hS⟩ := mem_biUnion.mp hr
      exact ih S _ ((Fintype.card_le_of_injective _ Subtype.val_injective).trans hι)
        (by omega) R hS

noncomputable def catalogue (n k : ℕ) (ι : Type) [Fintype ι] : Finset (Sheet ι) := by
  letI := Fintype.ofFinite (Tree n k ι)
  exact univ.image fun T : Tree n k ι => T.sheet id

theorem mem_catalogue (D : Sheet ι) : D ∈ catalogue n k ι ↔ ∃ T : Tree n k ι, T.sheet id = D := by
  unfold catalogue
  simp only [mem_image,mem_univ,true_and]

theorem catalogue_iff (X : ι → Fin d → K) :
    (∃ D ∈ catalogue n k ι, matchesSheet X D) ↔ ∃ T : Tree n k ι, T.fits X := by
  constructor
  · rintro ⟨D,hD,h⟩
    obtain ⟨T,rfl⟩ := (mem_catalogue _).mp hD
    exact ⟨T,(T.sheet_iff X id).mp h⟩
  · rintro ⟨T,hT⟩
    exact ⟨_,(mem_catalogue _).mpr ⟨T,rfl⟩,(T.sheet_iff X id).mpr hT⟩

theorem five_bounds {m : ℕ} (hm : m ≤ 126) {D : Sheet (Fin m)}
    (hD : D ∈ catalogue 126 5 (Fin m)) :
    D.card ≤ 26245 ∧ (∀ R ∈ D, R.card ≤ 126 ∧ ∀ y ∈ R, y.2.natAbs < 2^2685) ∧
    5*m + 6*D.card ≤ 158100 ∧ (∑ R ∈ D, R.card) ≤ 3306870 := by
  obtain ⟨T,rfl⟩ := (mem_catalogue _).mp hD
  have hc : (T.sheet id).card ≤ 26245 := (T.sheet_card id).trans (by decide +kernel)
  have he := T.entry_bound id (by decide) (by simpa using hm) (b := 4) le_rfl
  have hb : cap 126 4 < 2^2685 := by decide +kernel
  refine ⟨hc,fun R hr => ⟨(he R hr).1,fun y hy => ((he R hr).2 y hy).trans_lt hb⟩,
    by omega,?_⟩
  calc
    _ ≤ ∑ _ ∈ T.sheet id, 126 := sum_le_sum (fun R hr => (he R hr).1)
    _ = (T.sheet id).card * 126 := by simp
    _ ≤ _ := by omega

assert_kernel_only catalogue_iff
assert_kernel_only five_bounds
#print axioms Zakharov.Short.five_bounds
end Zakharov.Short
