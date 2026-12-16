import TetraStereo.Combinatorics.SlotRank
import TetraStereo.Combinatorics.SlotPattern

/-! # Four of five equal-parity labels lie on one support at rank at most four

A dependence between evaluation functionals has two sides. A nonnegative
normal vanishes on every label on one side exactly when it vanishes on
every label on the other. Neither side can be empty or a singleton because
the incident patterns are proper and incomparable. The smaller side thus
has size two, and a support through its pair contains both sides.
-/

namespace Zakharov.Lattice.NormalRules

open Finset Family Module
open scoped Classical

variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {f : Finset (Fin n) → Form5}
  {R : Finset (Fin n)} {c : Fin 5 → Fin 2}

private theorem evaluation_relation (b : Fin 5 → Row (Fin n)) (f : Finset (Fin n) → Form5)
    (low : normalRank f (nontrivialPeaks b) ≤ 4) (five : R.card = 5) :
    ∃ z : Fin n → ℚ, (∃ i ∈ R, z i ≠ 0) ∧ ∀ F ∈ nontrivialPeaks b,
      ∑ i ∈ R, z i * valueAt (fun l => b l i) (f F) = 0 := by
  let W := normalSpan f (nontrivialPeaks b)
  let v (i : ↥R) : Module.Dual ℚ W := (valueAt (fun l => b l i.val)).comp W.subtype
  have dep : ¬ LinearIndependent ℚ v := by
    intro li
    have le := li.fintype_card_le_finrank
    rw [Fintype.card_coe,five,Subspace.dual_finrank_eq] at le
    exact (by decide : ¬ (5 : ℕ) ≤ 4) (le.trans low)
  obtain ⟨w,hw,k,hk⟩ := Fintype.not_linearIndependent_iff.mp dep
  let z (i) := if h : i ∈ R then w ⟨i,h⟩ else 0
  have keep (i : ↥R) : z i.val = w i := by simp [z,i.property]
  refine ⟨z,⟨k.val,k.property,by rw [keep]; exact hk⟩,?_⟩
  intro F hF
  have e := LinearMap.congr_fun hw (⟨f F,normalSpan_mem f hF⟩ : W)
  rw [← sum_attach]
  simpa only [keep,v,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.zero_apply] using e

private theorem propagate (rules : NormalRules b f)
    (pos : ∀ F ∈ nontrivialPeaks b, ∀ i, 0 ≤ valueAt (fun l => b l i) (f F))
    (z : Fin n → ℚ) {F : Finset (Fin n)} (hf : F ∈ nontrivialPeaks b)
    (eq : ∑ i ∈ R, z i * valueAt (fun l => b l i) (f F) = 0)
    (sub : R.filter (fun i => 0 < z i) ⊆ F) :
    R.filter (fun i => z i < 0) ⊆ F := by
  have nonpos (i) (hi : i ∈ R) : z i * valueAt (fun l => b l i) (f F) ≤ 0 := by
    by_cases h : 0 < z i
    · rw [(rules.van F hf i).mpr (sub (mem_filter.mpr ⟨hi,h⟩)),mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (pos F hf i)
  intro i hi
  obtain ⟨mem,neg⟩ := mem_filter.mp hi
  have zero := (sum_eq_zero_iff_of_nonpos nonpos).mp eq i mem
  exact (rules.van F hf i).mp ((mul_eq_zero.mp zero).resolve_left neg.ne)

private theorem two_each {A B : Finset (Fin n)}
    (off : ∀ i ∈ R, incident b i ≠ nontrivialPeaks b)
    (incomp : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ¬ incident b i ⊆ incident b j)
    (ha : A ⊆ R) (hb : B ⊆ R) (dis : Disjoint A B) (some : (A ∪ B).Nonempty)
    (same : ∀ F ∈ nontrivialPeaks b, A ⊆ F ↔ B ⊆ F) : 2 ≤ A.card := by
  have ex (i) (hi : i ∈ R) : ∃ F ∈ nontrivialPeaks b, i ∉ F := by
    by_contra! all
    exact off i hi (Subset.antisymm (incident_sub b i)
      (fun F hf => mem_incident.mpr ⟨hf,all F hf⟩))
  obtain ⟨k,hk⟩ := some
  have ne : B.Nonempty := by
    by_contra! empty
    obtain ⟨F,hf,nk⟩ := ex k (union_subset ha hb hk)
    exact nk ((union_subset ((same F hf).mpr (by simp [empty])) (by simp [empty])) hk)
  obtain ⟨j,hj⟩ := ne
  have one : A.Nonempty := by
    obtain ⟨F,hf,nj⟩ := ex j (hb hj)
    by_contra! empty
    exact nj ((same F hf).mp (by simp [empty]) hj)
  by_contra! small
  obtain ⟨i,ai⟩ := one
  have eq : A = {i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ai)
    (by rw [card_singleton];omega)).symm
  apply incomp i (ha ai) j (hb hj) (fun e => disjoint_left.mp dis ai (e.symm ▸ hj))
  intro F hF
  obtain ⟨hf,mem⟩ := mem_incident.mp hF
  exact mem_incident.mpr ⟨hf,(same F hf).mp (by rw [eq]; exact singleton_subset_iff.mpr mem) hj⟩

theorem low_five (rules : NormalRules b f)
    (pos : ∀ F ∈ nontrivialPeaks b, ∀ i, 0 ≤ valueAt (fun l => b l i) (f F))
    (low : normalRank f (nontrivialPeaks b) ≤ 4)
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (sub : R ⊆ vertexColor b c) (five : R.card = 5)
    (off : ∀ i ∈ R, incident b i ≠ nontrivialPeaks b) :
    ∃ F ∈ nontrivialPeaks b, 4 ≤ (F ∩ R).card := by
  have deg (i) (hi : i ∈ R) : 3 ≤ degree b i :=
    degree_three ho hu hn (sub hi) (five.ge.trans (card_le_card sub))
  have meet (i) (hi : i ∈ R) (j) (hj : j ∈ R) :=
    rules.overlap low (off i hi) (off j hj)
  have inj := pattern_inj ho hu hn sub five.ge deg meet
  have incomp (i) (hi : i ∈ R) (j) (hj : j ∈ R) (ne : i ≠ j) :
      ¬ incident b i ⊆ incident b j := by
    intro inc
    have le := meet i hi j hj (fun e => ne (inj hi hj e))
    rw [inter_eq_left.mpr inc] at le
    exact (by decide : ¬ (3 : ℕ) ≤ 2) ((deg i hi).trans le)
  obtain ⟨z,⟨k,hk,nz⟩,eq⟩ := evaluation_relation b f low five
  let A := R.filter (fun i => 0 < z i)
  let B := R.filter (fun i => z i < 0)
  have ha : A ⊆ R := filter_subset _ _
  have hb : B ⊆ R := filter_subset _ _
  have dis : Disjoint A B := disjoint_left.mpr fun _ a b =>
    (mem_filter.mp a).2.not_ge (mem_filter.mp b).2.le
  have some : (A ∪ B).Nonempty := by
    rcases lt_or_gt_of_ne nz with neg|gt
    · exact ⟨k,mem_union_right _ (mem_filter.mpr ⟨hk,neg⟩)⟩
    · exact ⟨k,mem_union_left _ (mem_filter.mpr ⟨hk,gt⟩)⟩
  have same (F) (hf : F ∈ nontrivialPeaks b) : A ⊆ F ↔ B ⊆ F := by
    refine ⟨propagate rules pos z hf (eq F hf),?_⟩
    have neg : ∑ i ∈ R, -z i * valueAt (fun l => b l i) (f F) = 0 := by
      simp only [neg_mul,sum_neg_distrib,eq F hf,neg_zero]
    simpa [A,B] using propagate rules pos (fun i => -z i) hf neg
  have a := two_each off incomp ha hb dis some same
  have d := two_each off incomp hb ha dis.symm (by rwa [union_comm]) (fun F hf => (same F hf).symm)
  have le := card_le_card (union_subset ha hb)
  rw [card_union_of_disjoint dis] at le
  have get (U : Finset (Fin n)) (h : U ⊆ R) (two : U.card = 2) :
      ∃ F ∈ nontrivialPeaks b, U ⊆ F := by
    obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp two
    obtain ⟨F,hf⟩ := contact hu (sub (h (by simp))) (sub (h (by simp))) ij
    obtain ⟨fi,fj⟩ := mem_inter.mp hf
    exact ⟨F,(mem_incident.mp fi).1,by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨(mem_incident.mp fi).2,(mem_incident.mp fj).2⟩⟩
  obtain ⟨F,hf,af⟩ : ∃ F ∈ nontrivialPeaks b, A ⊆ F := by
    by_cases e : A.card = 2
    · exact get A ha e
    obtain ⟨F,hf,bf⟩ := get B hb (by omega)
    exact ⟨F,hf,(same F hf).mpr bf⟩
  have inc := subset_inter (union_subset af ((same F hf).mp af)) (union_subset ha hb)
  exact ⟨F,hf,le_trans (by rw [card_union_of_disjoint dis]; omega) (card_le_card inc)⟩

assert_kernel_only low_five
#print axioms Zakharov.Lattice.NormalRules.low_five
end Zakharov.Lattice.NormalRules
