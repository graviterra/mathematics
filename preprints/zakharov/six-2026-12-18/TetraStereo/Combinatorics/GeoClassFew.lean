import TetraStereo.Combinatorics.GeoClassPlus

/-!
# Counting only the deficient patches

These wrappers permit small or empty lists, arbitrarily many full
patches, and the four-facet case with at least one full facet.
-/
namespace Zakharov.Family
open Finset Specialize
open scoped Classical
variable {d n : ℕ} {γ : Type} [Fintype γ]

theorem fewPlus (f : Family (d+2) n) (b : Fin d → Row (Fin n))
    (h : ∀ i, f.Global (b i)) (hi : f.Free b)
    (S : γ → Support (Fin n)) (small : Fintype.card γ ≤ 3)
    (cover : ∀ w : Comparison (Fin n), (∀ j, w.agrees (b j)) →
      (∃ g, w.On (S g)) ∨ ∃ J, w.On J ∧ f.TwoGain b J)
    (gain : ∀ g, ∃ r, f.data (S g) r ∧ ¬ Generated (fun i k => b k i) (S g) r) :
    n ≤ L (d+2) := by
  cases isEmpty_or_nonempty γ with
  | inr hn =>
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card γ ≤ Fintype.card (Fin 3) by simpa using small)
    let s := Function.invFun e
    refine f.threePlus b h hi (fun i => S (s i)) ?_ (fun i => gain (s i))
    intro w hw
    rcases cover w hw with ⟨g,hg⟩|hf
    · exact Or.inl ⟨e g,by simpa [s,Function.leftInverse_invFun e.injective g] using hg⟩
    · exact Or.inr hf
  | inl hn =>
    have all (w : Comparison (Fin n)) (hw : ∀ j, w.agrees (b j)) :
        ∃ J, w.On J ∧ f.TwoGain b J :=
      (cover w hw).resolve_left (by rintro ⟨g,_⟩; exact isEmptyElim g)
    by_cases hf : ∃ J, f.TwoGain b J
    · obtain ⟨J,T,U,ht,_,nt,_⟩ := hf
      refine f.threePlus b h hi (fun _ => J) (fun w hw => Or.inr (all w hw)) ?_
      intro _
      refine ⟨T,ht,?_⟩
      rintro ⟨m,c,hm,a,ha⟩
      apply nt
      exact ⟨m,hm,fun k => k.elim c a,fun i hI => by
        simpa [Fintype.sum_option,layers,extra] using ha i hI⟩
    · let A := joinRows (fun i k => b k i) (0 : Fin 2 → Fin n → ℤ)
      have hu : UnitConfig A := by
        intro w hw
        have hb (j : Fin d) : w.agrees (b j) := by
          simpa only [A,joinRows,Equiv.symm_apply_apply,Sum.elim_inl] using
            hw (finSumFinEquiv (.inl j))
        obtain ⟨J,_,hJ⟩ := all w hb
        exact hf ⟨J,hJ⟩
      exact le_csSup (lBounded _) (show n ∈ lSizes (d+2) from ⟨A,hu⟩)

theorem deficient_count (f : Family (d+2) n) (b : Fin d → Row (Fin n))
    (h : ∀ i, f.Global (b i)) (hi : f.Free b)
    (S : γ → Support (Fin n))
    (cover : ∀ w : Comparison (Fin n), (∀ j, w.agrees (b j)) → ∃ g, w.On (S g))
    (gain : ∀ g, ¬ f.TwoGain b (S g) →
      ∃ r, f.data (S g) r ∧ ¬ Generated (fun i k => b k i) (S g) r)
    (small : #(univ.filter fun g => ¬ f.TwoGain b (S g)) ≤ 3) :
    n ≤ L (d+2) := by
  let D := univ.filter fun g => ¬ f.TwoGain b (S g)
  refine f.fewPlus b h hi (fun g : ↥D => S g.val) ?_ ?_ ?_
  · exact (Fintype.card_coe D).le.trans small
  · intro w hw
    obtain ⟨g,hg⟩ := cover w hw
    by_cases hf : f.TwoGain b (S g)
    · exact Or.inr ⟨S g,hg,hf⟩
    · exact Or.inl ⟨⟨g,mem_filter.mpr ⟨mem_univ _,hf⟩⟩,hg⟩
  · exact fun g => gain g.val (mem_filter.mp g.property).2

theorem fourPatches (f : Family (d+2) n) (b : Fin d → Row (Fin n))
    (h : ∀ i, f.Global (b i)) (hi : f.Free b)
    (S : Fin 4 → Support (Fin n))
    (cover : ∀ w : Comparison (Fin n), (∀ j, w.agrees (b j)) → ∃ g, w.On (S g))
    (gain : ∀ g, ¬ f.TwoGain b (S g) →
      ∃ r, f.data (S g) r ∧ ¬ Generated (fun i k => b k i) (S g) r)
    (full : ∃ g, f.TwoGain b (S g)) :
    n ≤ L (d+2) := by
  apply f.deficient_count b h hi S cover gain
  obtain ⟨g,hg⟩ := full
  have lt : #(univ.filter fun g => ¬ f.TwoGain b (S g)) < #(univ : Finset (Fin 4)) :=
    card_lt_card ⟨filter_subset _ _,fun le => (mem_filter.mp (le (mem_univ g))).2 hg⟩
  rw [card_univ,Fintype.card_fin] at lt
  omega

assert_kernel_only fewPlus
assert_kernel_only deficient_count
assert_kernel_only fourPatches
end Zakharov.Family
