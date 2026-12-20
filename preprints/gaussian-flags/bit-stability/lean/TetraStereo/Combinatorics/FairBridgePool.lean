import TetraStereo.Combinatorics.FairBridgeSelector

/-! # Add and erase an arbitrary auxiliary pool on indicator schedules

The shift argument is applied only after all borrowed bits disappear.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit
open scoped Classical
noncomputable section
variable {ι ζ : Type}

def left (ζ : Type) : ι ↪ ι ⊕ ζ := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩
def right (ι : Type) : ζ ↪ ι ⊕ ζ := ⟨Sum.inr,fun _ _ => Sum.inr.inj⟩

def extend (ζ : Type) (p : Equiv.Perm (Bits ι)) : Equiv.Perm (Bits (ι ⊕ ζ)) where
  toFun x := Sum.elim (p (x ∘ Sum.inl)) (x ∘ Sum.inr)
  invFun x := Sum.elim (p.symm (x ∘ Sum.inl)) (x ∘ Sum.inr)
  left_inv x := by
    funext i
    cases i with
    | inl j =>
      change p.symm (p (x ∘ Sum.inl)) j = _
      rw [Equiv.symm_apply_apply]
      rfl
    | inr j => rfl
  right_inv x := by
    funext i
    cases i with
    | inl j =>
      change p (p.symm (x ∘ Sum.inl)) j = _
      rw [Equiv.apply_symm_apply]
      rfl
    | inr j => rfl

@[simp] theorem extend_id (ζ : Type) : extend ζ (1 : Equiv.Perm (Bits ι)) = 1 := by
  apply Equiv.ext
  intro x
  funext i
  cases i <;> rfl

variable [Fintype ι] [Fintype ζ] (u : (ι ⊕ ζ) ↪ ℕ)

theorem lifted_extend (p : Equiv.Perm (Bits ι)) :
    lifted u (extend ζ p) = lifted ((left ζ).trans u) p := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  funext i
  by_cases e : ∃ j, u j = i
  · obtain ⟨j,rfl⟩ := e
    rw [lifted_at]
    cases j with
    | inl j => exact (lifted_at ((left ζ).trans u) p x j).symm
    | inr j =>
      symm
      apply lifted_out
      intro a ne
      have q : Sum.inl a = (Sum.inr j : ι ⊕ ζ) := u.injective ne
      cases q
  rw [lifted_out _ _ _ (not_exists.mp e),
    lifted_out _ _ _ (fun j => not_exists.mp e (Sum.inl j))]

variable [DecidableEq ι] [DecidableEq ζ] {S : Rules} (h : Output S)

omit [Fintype ι] in
theorem indicator_as {n : ℕ} (c : Fin n ↪ ι) (a : ι) :
    indicator c a = CubePaths.signed (insert a (Finset.univ.map c)) true := by
  funext i
  simp [indicator,CubePaths.signed,CubePaths.indicator,Set.mem_range]

theorem drop_pool {n : ℕ} (c : Fin n ↪ ι) (a : ι) (p : Equiv.Perm (Bits ι)) :
    schedule h u (extend ζ p) (indicator (c.trans (left ζ)) (Sum.inl a)) =
      schedule h ((left ζ).trans u) p (indicator c a) := by
  unfold schedule mixed
  rw [lifted_extend,indicator_as,indicator_as,
    flat_map h u ((left ζ).trans u) (left ζ) _ _ (fun _ _ => rfl),
    Finset.map_insert,Finset.map_map]
  rfl

#print axioms lifted_extend
#print axioms drop_pool
end
end Graviterra.FairBridge
