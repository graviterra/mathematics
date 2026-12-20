import TetraStereo.Combinatorics.SeedSplit

/-! Exact finite-rank domination for any number of disjoint axes.
Only the axis masses, nesting and the disjoint matrix equations enter. -/
namespace Graviterra.Seed
open RankForcing RankForcing.Table SignedOrbit SignedSelection BoxTerms CopyGrid
  MeasureTheory Set
noncomputable section
variable {R : Rules} {ι : Type} [DecidableEq ι] [Fintype ι]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ}
  {X : ι → Axis Label}
local notation "J" => interpret R
local notation "K" => termRank R

structure Axes (R : Rules) (μ : Measure ℝ) (X : ι → Axis Label) where
  ind : Independent disjointBoxes R
  supp : ι → Finset ℕ
  dis : Pairwise fun i j => Disjoint (supp i) (supp j)
  owns : ∀ i p, Here (supp i) (X i p)
  nest : ∀ i p q, p ≤ q → R.r (.meet (X i q) (X i p)) = R.r (X i q)
  mass : ∀ i p, R.r (X i p) = μ.real (Ici p)

omit [DecidableEq ι] [Fintype ι] in
lemma contribution (H : Axes R μ X) {j : ι} {t : Finset ℕ}
    (d : Disjoint (H.supp j) t) (p q : ℚ) (le : p ≤ q)
    (v w : Term Label 1) (own : Here t v)
    (fits : J (X j p) ⊓ J v ≤ J w) :
    μ.real (Ico (p:ℝ) q) * R.r v ≤
      (K).r (J (X j p) ⊓ J w) - (K).r (J (X j q) ⊓ J w) := by
  have sub : J (X j q) ≤ J (X j p) := by
    rw [interpretLe,H.nest _ _ _ le,sub_self]
  have g := (K).cell sub sub fits (prod H.ind d (H.owns _ _) own)
    (by rw [sup_idem]; exact prod H.ind d (H.owns _ _) own)
  rw [sup_idem,inf_idem,sub_self,sub_zero,termSize,termSize,termSize,H.mass,H.mass] at g
  rw [show Ico (p:ℝ) (q:ℝ) = Ici (p:ℝ) \ Ici (q:ℝ) by ext; simp,
    measureReal_diff (Ici_subset_Ici.mpr (by exact_mod_cast le)) measurableSet_Ici]
  exact g

lemma below (R : Rules) (f : ℤ → Term Label 1) (ks : List ℤ) (k : ℤ) (hk : k ∈ ks) :
    interpret R (f k) ≤ interpret R (meshJoin f ks) := by
  induction ks with
  | nil => simp at hk
  | cons i is ih =>
    rw [meshJoin,← asSup]
    rcases List.mem_cons.mp hk with rfl|h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

lemma hereMono {s t : Finset ℕ} (le : s ⊆ t) {n : ℕ} {a : Term Label n}
    (h : BlockProgram.onBlock Supported s a) : BlockProgram.onBlock Supported t a := by
  induction a with
  | gen _ => exact supported_mono le h
  | zero | all => trivial
  | meet _ _ u v | join _ _ u v => exact ⟨u h.1,v h.2⟩
  | push _ _ u | pull _ _ u => exact u h

set_option maxHeartbeats 600000 in
theorem fund (H : Axes R μ X) (hm : 0 < m)
    (l : List ι) (hl : l.Nodup) (v p : ℚ) (q : ℕ) :
    (iid μ ι).real (event m l.toFinset (Real.sqrt q * p - v)) ≤
      R.r (walk m (pass q p) (l.map X) v (.all 1)) := by
  induction l generalizing v with
  | nil =>
    rw [List.toFinset_nil,List.map_nil,walk]
    split
    · have one : R.r (.all 1) = 1 := by simpa using R.norm 1
      rw [one]
      exact measureReal_le_one
    · rename_i bad
      have lt := lt_of_not_ge (mt (pass_iff q p v).mpr bad)
      have empty : event (ι := ι) m ∅ (Real.sqrt q * p - v) = ∅ := by
        ext x
        simp [event,lt]
      rw [empty,measureReal_empty,R.zero]
  | cons j l ih =>
    obtain ⟨nj,nd⟩ := List.nodup_cons.mp hl
    have hj : j ∉ l.toFinset := by simpa using nj
    let t := l.toFinset.biUnion H.supp
    have d : Disjoint (H.supp j) t := by
      refine Finset.disjoint_left.mpr fun i h hi => ?_
      obtain ⟨k,hk,r⟩ := Finset.mem_biUnion.mp hi
      exact Finset.disjoint_left.mp (H.dis (show j ≠ k by rintro rfl; contradiction)) h r
    have localTail : ∀ y ∈ l.map X, ∀ p, Here t (y p) := by
      intro y hy p
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
      have sub : H.supp k ⊆ t :=
        fun i hi => Finset.mem_biUnion.mpr ⟨k,List.mem_toFinset.mpr hk,hi⟩
      exact hereMono sub (H.owns k p)
    let w := walk m (pass q p) ((j::l).map X) v (.all 1)
    let r (k : ℤ) : ℚ := k / (m:ℚ)
    rw [List.toFinset_cons]
    refine telescope hm _ _ j (fun x hx => hx.1 _ (Finset.mem_insert_self _ _))
      (fun k => (K).r (J (X j (r k)) ⊓ J w))
      (fun _ => (K).nonneg _) (fun _ => ((K).mono inf_le_right).trans_eq (termSize R w)) ?_
    intro k hk
    let b := Real.sqrt q * p - (v:ℝ)
    let a := walk m (pass q p) (l.map X) (v+r k) (.all 1)
    have spl := splitWalk H.ind d (H.owns j (r k)) m (pass q p) (l.map X)
      localTail (v+r k) (b := .all 1) (c := .meet (.all 1) (X j (r k)))
      trivial (by rw [← asInf,inf_comm])
    have fits : J (X j (r k)) ⊓ J a ≤ J w := by
      rw [show J a = J (walk m (pass q p) (l.map X) (v+r k) (.all 1)) from rfl,← spl.2]
      unfold w
      rw [List.map_cons,walk]
      exact below R (fun h => walk m (pass q p) (l.map X) (v+r h)
        (.meet (.all 1) (X j (r h)))) (meshIndices m) k hk
    have le : r k ≤ r (k+1) := by
      unfold r
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast
      linarith
    refine (measureReal_mono (μ := iid μ ι) (slice hj m b k)).trans ?_
    rw [sliceIndependent μ hj]
    refine le_trans ?_ (contribution H d _ _ le a w spl.1 fits)
    have u := ih nd (v+r k)
    rw [show b - (k:ℝ)/m = Real.sqrt q * p - ((v+r k:ℚ):ℝ) by
      unfold b r; push_cast; ring]
    have e : ((r k):ℝ) = (k:ℝ)/m := by simp [r]
    have e' : ((r (k+1)):ℝ) = ((k:ℝ)+1)/m := by simp [r]
    rw [e,e']
    exact mul_le_mul_of_nonneg_left u measureReal_nonneg

#print axioms contribution
#print axioms fund
end
end Graviterra.Seed
