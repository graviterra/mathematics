import TetraStereo.Combinatorics.UniversalOrbitValence

/-! # Connectivity of every finite triene chain

Each retained hydrogen is one bond from its original carbon. Consecutive
carbons connect every local block to its carbon zero. Finally each C2–C15
junction joins the carbon cycles of two consecutive blocks.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
variable {n : ℕ}

abbrev Linked (a b : Address n) :=
  Relation.ReflTransGen (fun x y : Address n => 0 < bond x y) a b

private theorem reverse {a b : Address n} (h : Linked a b) : Linked b a :=
  Relation.ReflTransGen.symmetric (fun {_ _} e => by rw [comm]; exact e) h

private theorem carbon_path (k : Fin n) (i : Fin 66) (hi : i.val < 24) :
    Linked (k,0) (k,i) := by
  rcases i with ⟨i,lt⟩
  change i < 24 at hi
  induction i with
  | zero => exact .refl
  | succ i ih =>
    refine (ih (by omega) (by omega)).tail ?_
    rw [same_bond (present_safe (by dsimp; omega)) (present_safe (by dsimp; omega))]
    have c := Triple.cycle ⟨i,by omega⟩
    change Triple.order i ((i+1)%24) = _ at c
    rw [Nat.mod_eq_of_lt hi] at c
    change 0 < Triple.order i (i+1)
    rw [c]
    split <;> decide

theorem local_path {k : Fin n} {i : Fin 66} (hi : Present (k,i)) : Linked (k,0) (k,i) := by
  by_cases h : i.val < 24
  · exact carbon_path k i h
  have f : ∀ j : Fin 66, 24 ≤ j.val → host j < 24 ∧ Triple.order (host j) j = 1 := by
    decide +kernel
  obtain ⟨lt,e⟩ := f i (not_lt.mp h)
  refine (carbon_path k ⟨host i,by omega⟩ lt).tail ?_
  rw [same_bond (present_safe (by dsimp; omega)) hi]
  change 0 < Triple.order (host i) i
  rw [e]
  decide

private theorem block_path (hn : 0 < n) (k : Fin n) :
    Linked (⟨0,hn⟩,0) (k,0) := by
  rcases k with ⟨k,lt⟩
  induction k with
  | zero => exact .refl
  | succ k ih =>
    let l : Fin n := ⟨k,by omega⟩
    let r : Fin n := ⟨k+1,lt⟩
    have join : 0 < bond (l,2) (r,15) := by rw [junction rfl]; decide
    exact (((ih l.isLt).trans (carbon_path l 2 (by decide))).tail join).trans
      (reverse (carbon_path r 15 (by decide)))

theorem connected {a b : Address n} (ha : Present a) (hb : Present b) :
    Relation.ReflTransGen (fun x y : Address n => 0 < bond x y) a b := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.1.isLt
  have p := (block_path hn a.1).trans (local_path ha)
  have q := (block_path hn b.1).trans (local_path hb)
  exact (reverse p).trans q

assert_kernel_only local_path
assert_kernel_only connected
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
