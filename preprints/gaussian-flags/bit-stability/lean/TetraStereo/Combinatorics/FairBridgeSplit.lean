import TetraStereo.Combinatorics.FairBridgeControl
import TetraStereo.Combinatorics.FairBridgeSelector

/-! # Split the actual switch into two equal control banks -/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit
open scoped Classical
noncomputable section
variable (k : ℕ)

def both : (Bool × Fin (2*k)) ≃ Fin (4*k) :=
  Fintype.equivOfCardEq (by simp;omega)

def bank (b : Bool) : Fin (2*k) ↪ Slots k :=
  ⟨fun i => some (both k (b,i)),by
    intro i j e
    exact (Prod.mk.inj ((both k).injective (Option.some.inj e))).2⟩

theorem in_bank (b : Bool) (i : Fin (2*k)) : some (both k (b,i)) ∈ Set.range (bank k b) :=
  ⟨i,rfl⟩

theorem apart_bank {b d : Bool} (ne : b ≠ d) (i : Fin (2*k)) :
    some (both k (b,i)) ∉ Set.range (bank k d) := by
  rintro ⟨j,eq⟩
  exact ne (Prod.mk.inj ((both k).injective (Option.some.inj eq.symm))).1

def pin : Slots k → ℝ := CubePaths.signed {none} true

theorem bank_sum : indicator (bank k false) none + indicator (bank k true) none =
    pin k + fun _ => 1 := by
  funext i
  cases i with
  | none => norm_num [indicator,pin,CubePaths.signed,CubePaths.indicator]
  | some i =>
    obtain ⟨⟨b,j⟩,rfl⟩ := (both k).surjective i
    cases b
    · simp [indicator,pin,CubePaths.signed,CubePaths.indicator,in_bank k false j,
        apart_bank k (by decide : false ≠ true) j]
    simp [indicator,pin,CubePaths.signed,CubePaths.indicator,in_bank k true j,
      apart_bank k (by decide : true ≠ false) j]

theorem unarmed (b : Bool) (x : Bits (Slots k))
    (w : ¬∀ j, x (bank k b j) = false) : (switch k).symm x none = x none := by
  change control k x none = _
  rw [control,if_neg]
  intro e
  exact w (fun j => congrFun e (both k (b,j)))

#print axioms bank_sum
#print axioms unarmed
end
end Graviterra.FairBridge
