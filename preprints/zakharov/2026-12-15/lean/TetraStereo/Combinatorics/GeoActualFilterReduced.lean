import TetraStereo.Combinatorics.GeoActualFilter
import TetraStereo.Combinatorics.GeoActualFilterMoments

/-!
# Five remaining choices at mass nineteen, three at twenty

The indices displayed in `remaining` start at zero. With one-based
numbering the nineteen-label choices are 3, 8, 10, 11 and 12.
The twenty-label choices are 3, 8 and 10.
-/
namespace Zakharov.Family
open Finset Face Ten
namespace ModelFilter

def remaining (m : ℕ) : List Sites :=
  if m = 19 then [model2,model7,model9,model10,model11]
  else if m = 20 then [model2,model7,model9]
  else []

theorem keep {m : ℕ} {s : Sites} {Y : Configuration (Fin m) 3}
    (hs : s ∈ allowed m) (mem : ∀ i, Y i ∈ s) (rules : CutRules Y) :
    s ∈ remaining m := by
  by_cases eq : m = 19
  · subst m
    have ne1 : s ≠ model1 := by
      rintro rfl
      exact no2 rules mem
    have ne8 : s ≠ model8 := by
      rintro rfl
      exact no9 rules mem
    simpa only [allowed,remaining,if_true,List.mem_cons,ne1,ne8,false_or] using hs
  · simpa only [allowed,remaining,if_neg eq] using hs

assert_kernel_only keep
end ModelFilter

def ReducedShadow (t : Face.Facet) :=
  t.Bounded ∧ ∃ m : ℕ, 19 ≤ m ∧ m ≤ 20 ∧ t.mass = m ∧
    ∃ sites ∈ ModelFilter.remaining m, ∃ Y : Configuration (Fin m) 3, (∀ i, Y i ∈ sites) ∧
    CutRules Y ∧ ∃ Z : Fin m → Site, ∃ a b c d, Distinct a b c d ∧
      (∀ i, ∑ j, (Z i j).val = 3) ∧ (∀ i, Z i d = 0) ∧
      (∀ j, Generated Y (fun _ => True) (fun i => tetraCoord Z i j)) ∧
      Full ![fun i => tetraCoord Z i a, fun i => tetraCoord Z i b] ∧ t = table Z a b c d

theorem Filtered.reduced {t : Face.Facet} (h : Filtered t) : ReducedShadow t := by
  obtain ⟨ht,m,lo,hi,eq,s,hs,Y,mem,rules,proj⟩ := h
  exact ⟨ht,m,lo,hi,eq,s,ModelFilter.keep hs mem rules,Y,mem,rules,proj⟩

theorem Shadow.reduced {t : Face.Facet} (h : Shadow t) : ReducedShadow t :=
  h.filtered.reduced

theorem Shadow.listed_of_reduced {t : Face.Facet} (h : Shadow t)
    (tables : ∀ r, ReducedShadow r → r.Listed) : t.Listed :=
  tables t h.reduced

assert_kernel_only Shadow.reduced
assert_kernel_only Shadow.listed_of_reduced
end Zakharov.Family
