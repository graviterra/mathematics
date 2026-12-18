import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The exact loss at a score threshold for an involution is the
excess dimension of the two projected column spaces. -/
namespace Graviterra.PlaneLoss
open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
local notation "Op" => V →ₗ[ℚ] V
local notation "Space" => Submodule ℚ V

private theorem direct (X : Op) (h : ∀ v, X (X v) = v) (A : Space) :
    Disjoint (A.map (LinearMap.id + X)) (A.map (LinearMap.id - X)) := by
  rw [Submodule.disjoint_def]
  rintro v ⟨a,_,ha⟩ ⟨b,_,hb⟩
  change a + X a = v at ha
  change b - X b = v at hb
  have hp : X v = v := by rw [← ha,map_add,h,add_comm]
  have hn : X v = -v := by rw [← hb,map_sub,h,neg_sub]
  have hz : (2:ℚ) • v = 0 := by rw [two_smul]; exact (congrArg (· + v) (hp.symm.trans hn)).trans (neg_add_cancel v)
  exact (smul_eq_zero.mp hz).resolve_left (by decide)

theorem split (X : Op) (A : Space) :
    A.map (LinearMap.id + X) ⊔ A.map (LinearMap.id - X) = A ⊔ A.map X := by
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨a,ha,rfl⟩
      exact Submodule.mem_sup.mpr ⟨a,ha,X a,⟨a,ha,rfl⟩,rfl⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact Submodule.mem_sup.mpr ⟨a,ha,-X a,⟨-a,A.neg_mem ha,map_neg X a⟩,
        (sub_eq_add_neg _ _).symm⟩
  · apply sup_le
    · intro a ha
      refine Submodule.mem_sup.mpr ⟨_,⟨(1/2:ℚ) • a,A.smul_mem _ ha,rfl⟩,
        _,⟨(1/2:ℚ) • a,A.smul_mem _ ha,rfl⟩,?_⟩
      simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.id_apply,map_smul]
      module
    · rintro _ ⟨a,ha,rfl⟩
      refine Submodule.mem_sup.mpr ⟨_,⟨(1/2:ℚ) • a,A.smul_mem _ ha,rfl⟩,
        _,⟨(-1/2:ℚ) • a,A.smul_mem _ ha,rfl⟩,?_⟩
      simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.id_apply,map_smul]
      module

theorem rankIdentity [FiniteDimensional ℚ V] (X : Op) (h : ∀ v, X (X v) = v)
    (A : Space) :
    finrank ℚ ↥(A.map (LinearMap.id + X)) + finrank ℚ ↥(A.map (LinearMap.id - X))
      = finrank ℚ ↥(A ⊔ A.map X) := by
  have d := Submodule.finrank_sup_add_finrank_inf_eq
    (A.map (LinearMap.id + X)) (A.map (LinearMap.id - X))
  rw [(direct X h A).eq_bot,finrank_bot,add_zero,split] at d
  exact d.symm

#print axioms rankIdentity
end Graviterra.PlaneLoss
