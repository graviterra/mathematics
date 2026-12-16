import TetraStereo.Combinatorics.UniversalOrbitRead

/-! # An indexed chain of covalently linked trienes -/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip Twist FM Circuit
open scoped InnerProductSpace
noncomputable section

/-- All carbon labels and the retained hydrogen labels are live. A
junction replaces H30 on its left and H41 on its right by a single bond. -/
abbrev Address (n : ℕ) := Fin n × Fin 66

variable {n : ℕ}

def Present (a : Address n) : Prop :=
  (a.2.val ≠ 30 ∨ ¬ a.1.val + 1 < n) ∧ (a.2.val ≠ 41 ∨ ¬ 0 < a.1.val)

instance (a : Address n) : Decidable (Present a) := by unfold Present; infer_instance

def forward (a b : Address n) : ℕ :=
  if a.1.val + 1 = b.1.val ∧ a.2.val = 2 ∧ b.2.val = 15 then 1 else 0

def bond (a b : Address n) : ℕ :=
  if Present a ∧ Present b then
    (if a.1 = b.1 then Triple.order a.2 b.2 else 0) + forward a b + forward b a
  else 0

theorem comm (a b : Address n) : bond a b = bond b a := by
  have e : Triple.order a.2 b.2 = Triple.order b.2 a.2 := Nat.add_comm _ _
  by_cases ha : Present a <;> by_cases hb : Present b <;>
    simp [bond,ha,hb,e,eq_comm (a := b.1) (b := a.1),add_comm,add_left_comm,add_assoc]

theorem present_safe {k : Fin n} {i : Fin 66} (h : i.val < 30) :
    Present (k,i) := ⟨Or.inl (by dsimp; omega),Or.inl (by dsimp; omega)⟩

theorem same_bond {k : Fin n} {i j : Fin 66} (hi : Present (k,i)) (hj : Present (k,j)) :
    bond (k,i) (k,j) = Triple.order i j := by
  simp [bond,hi,hj,forward]

theorem junction {k l : Fin n} (e : k.val + 1 = l.val) :
    bond (k,2) (l,15) = 1 := by
  have ne : k ≠ l := by rintro rfl; omega
  simp [bond,present_safe (i := 2) (by decide),present_safe (i := 15) (by decide),forward,e,ne]

theorem no_loop (a : Address n) : bond a a = 0 := by
  have h : ∀ i : Fin 66, Triple.order i i = 0 := by decide +kernel
  simp [bond,h,forward]

theorem off_block {a b : Address n} (e : a.1 ≠ b.1) (ha : Present a) (hb : Present b) :
    bond a b = forward a b + forward b a := by simp [bond,ha,hb,e]

assert_kernel_only comm
assert_kernel_only same_bond
assert_kernel_only junction
assert_kernel_only no_loop
assert_kernel_only off_block
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
