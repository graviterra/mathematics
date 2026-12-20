import TetraStereo.Combinatorics.UniversalPP
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
A constructive rational linear-system test. Eliminate one unknown by
projecting along its column using the first nonzero row. A zero column
uses the identity projection. The recursion is on the list of unknowns.
-/
namespace Graviterra.UniversalPP

class Cover (ι : Type*) where
  all : List ι
  mem : ∀ i, i ∈ all

instance (n : ℕ) : Cover (Fin n) where
  all := List.finRange n
  mem := by simp

variable {ι κ : Type*}

instance [Cover ι] [Cover κ] : Cover (ι ⊕ κ) where
  all := Cover.all.map Sum.inl ++ Cover.all.map Sum.inr
  mem := by rintro (i|i) <;> simp [Cover.mem]

instance [Cover ι] [Cover κ] : Cover (ι × κ) where
  all := Cover.all.flatMap fun i => Cover.all.map (Prod.mk i)
  mem := by
    rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i, Cover.mem i, List.mem_map.mpr ⟨j, Cover.mem j, rfl⟩⟩

namespace Solver
variable [Cover κ]

def pivot (a : κ → ℚ) : Option κ :=
  Cover.all.find? fun j => decide (a j ≠ 0)

def weight (a : κ → ℚ) : (κ → ℚ) →ₗ[ℚ] ℚ :=
  match pivot a with
  | none => 0
  | some j => (a j)⁻¹ • LinearMap.proj j

def project (a : κ → ℚ) : (κ → ℚ) →ₗ[ℚ] (κ → ℚ) :=
  LinearMap.id - (weight a).smulRight a

lemma project_apply (a b : κ → ℚ) : project a b = b - weight a b • a := rfl

lemma project_self (a : κ → ℚ) : project a a = 0 := by
  rw [project_apply]
  unfold weight
  cases h : pivot a with
  | none =>
    have e : a = 0 := by
      funext j
      have h' := List.find?_eq_none.mp h j (Cover.mem j)
      simpa using h'
    simp [e]
  | some j =>
    have h' : a j ≠ 0 := by simpa using List.find?_some (p := fun i => decide (a i ≠ 0)) h
    change a - ((a j)⁻¹ * a j) • a = 0
    rw [inv_mul_cancel₀ h', one_smul, sub_self]

lemma lift (a b v : κ → ℚ) (h : project a v = project a b) :
    ∃ c : ℚ, v + c • a = b := by
  refine ⟨weight a b - weight a v, ?_⟩
  rw [project_apply, project_apply] at h
  rw [sub_smul, ← add_sub_assoc, add_comm v, add_sub_assoc, h, add_sub_cancel]

variable [DecidableEq ι]

/-- A solution supported on the variables still available. -/
def Reach (u : List ι) (M : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (b : κ → ℚ) : Prop :=
  ∃ x : ι → ℚ, (∀ i, i ∉ u → x i = 0) ∧ M x = b

def unitVec (i : ι) : ι → ℚ := Pi.single i (1 : ℚ)

omit [Cover κ] [DecidableEq ι] in
lemma empty (M : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (b : κ → ℚ) :
    Reach [] M b ↔ b = 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [show x = 0 by funext i; exact hx i (by simp), map_zero]
  rintro rfl
  exact ⟨0,fun _ _ => rfl,map_zero M⟩

lemma step (i : ι) (u : List ι) (M : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (b : κ → ℚ) :
    Reach (i :: u) M b ↔
      Reach u ((project (M (unitVec i))).comp M) (project (M (unitVec i)) b) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x - x i • unitVec i, ?_, ?_⟩
    · intro j hj
      by_cases h : j = i
      · subst j; simp [unitVec]
      simp [unitVec, h, hx j (by simp [hj,h])]
    simp [map_sub, map_smul, project_self]
  rintro ⟨x,hx,he⟩
  obtain ⟨c,hc⟩ := lift (M (unitVec i)) b (M x) he
  refine ⟨x + c • unitVec i, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, not_or] at hj
    simp [unitVec,hj.1,hx j hj.2]
  rw [map_add,map_smul,hc]

def test (u : List ι) (M : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (b : κ → ℚ) : Bool :=
  match u with
  | [] => Cover.all.all fun j => decide (b j = 0)
  | i :: l =>
    let p := project (M (unitVec i))
    test l (p.comp M) (p b)

lemma correctness (u : List ι) (M : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (b : κ → ℚ) :
    test u M b = true ↔ Reach u M b := by
  induction u generalizing M b with
  | nil =>
    rw [empty, test, List.all_eq_true]
    constructor
    · intro h
      funext j
      exact of_decide_eq_true (h j (Cover.mem j))
    · rintro rfl j _
      exact decide_eq_true rfl
  | cons i l ih =>
    rw [step,test]
    exact ih _ _

theorem solve [Cover ι] (M : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (b : κ → ℚ) :
    test Cover.all M b = true ↔ ∃ x, M x = b := by
  rw [correctness]
  exact ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩, fun ⟨x,h⟩ =>
    ⟨x,fun i hi => False.elim (hi (Cover.mem i)),h⟩⟩

#print axioms solve
end Solver
end Graviterra.UniversalPP
