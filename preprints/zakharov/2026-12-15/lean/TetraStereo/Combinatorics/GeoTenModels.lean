import TetraStereo.Combinatorics.GeoTenLink
import TetraStereo.Combinatorics.GeoTenWitness
import TetraStereo.Combinatorics.GeoTenSearchAll

/-!
# A unit configuration in any of the twelve charts has at most nine labels

Both the geometric exclusions and the search over subsets are checked in Lean.
Exhaustiveness of the choice of charts is a separate geometric question.
-/
namespace Zakharov.Ten
def models : List Sites :=
  [model0,model1,model2,model3,model4,model5,
   model6,model7,model8,model9,model10,model11]

theorem all_bounded : ∀ sites ∈ models, Bounded sites := by
  intro sites h
  simp only [models,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certify model0 blocks0 (@inst0) (@avoid0)
  · exact certify model1 blocks1 (@inst1) (@avoid1)
  · exact certify model2 blocks2 (@inst2) (@avoid2)
  · exact certify model3 blocks3 (@inst3) (@avoid3)
  · exact certify model4 blocks4 (@inst4) (@avoid4)
  · exact certify model5 blocks5 (@inst5) (@avoid5)
  · exact certify model6 blocks6 (@inst6) (@avoid6)
  · exact certify model7 blocks7 (@inst7) (@avoid7)
  · exact certify model8 blocks8 (@inst8) (@avoid8)
  · exact certify model9 blocks9 (@inst9) (@avoid9)
  · exact certify model10 blocks10 (@inst10) (@avoid10)
  · exact certify model11 blocks11 (@inst11) (@avoid11)

def Covered {n : ℕ} (X : Configuration (Fin n) 3) : Prop :=
  ∃ sites ∈ models, Fits X sites

theorem nine {n : ℕ} {X : Configuration (Fin n) 3}
    (hx : UnitConfig X) (hc : Covered X) : n ≤ 9 := by
  obtain ⟨sites,hm,fit⟩ := hc
  exact all_bounded sites hm hx fit

assert_kernel_only all_bounded
assert_kernel_only nine
end Zakharov.Ten
