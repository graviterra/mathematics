import TetraStereo.Combinatorics.TreeExtendBalls

/-! # One more leaf

Include equality as a finer level even when it is absent from the
original chain. This prevents the next image colliding with an earlier
one. A single transposition then corrects an arbitrary ambient bijection.
-/
namespace Graviterra.TreeExtend
open scoped Classical
noncomputable section

variable {A B I J : Type*} {R : I → Setoid A} {S : I → Setoid B}

def leaf (R : I → Setoid A) : Option I → Setoid A
  | none => ⊥
  | some i => R i

theorem Aligned.reindex (h : Aligned R S) (p : J → I) :
    Aligned (R ∘ p) (S ∘ p) :=
  ⟨h.size,fun i j => h.nested (p i) (p j),fun i => h.balls (p i)⟩

def Matches (R : I → Setoid A) (S : I → Setoid B) (f : A ≃ B) (K : Finset A) :=
  ∀ i x, x ∈ K → ∀ y, y ∈ K → ((R i).r x y ↔ (S i).r (f x) (f y))

private theorem card_one {X : Type*} (a : X) : Nat.card {x // x = a} = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨a,rfl⟩,fun z => Subtype.ext z.property⟩

variable [Finite A] [Finite B] {f : A ≃ B} {K : Finset A}

omit [Finite A] [Finite B] in
theorem Aligned.leaves (h : Aligned R S) : Aligned (leaf R) (leaf S) where
  size := h.size
  nested := by
    rintro (_|i) (_|j)
    · exact Or.inl ⟨le_rfl,le_rfl⟩
    · exact Or.inl ⟨bot_le,bot_le⟩
    · exact Or.inr ⟨bot_le,bot_le⟩
    exact h.nested i j
  balls := by
    rintro (_|i) x y
    · exact (card_one x).trans (card_one y).symm
    exact h.balls i x y

theorem Aligned.next (h : Aligned R S) (m : Matches R S f K) (x : A) :
    ∃ y : B, (∀ z ∈ K, x = z ↔ y = f z) ∧
      ∀ i z, z ∈ K → ((R i).r x z ↔ (S i).r y (f z)) := by
  let p := Prod.fst (α := Option I) (β := ↥K)
  let a := fun j : Option I × ↥K => j.2.val
  have e (i j : Option I × ↥K) :
      (leaf R (p j)).r (a i) (a j) ↔ (leaf S (p j)).r (f (a i)) (f (a j)) := by
    rcases j with ⟨_|l,z⟩
    · exact f.injective.eq_iff.symm
    exact m l _ i.2.property _ z.property
  obtain ⟨y,u⟩ := (h.leaves.reindex p).copy (a := a) (b := f ∘ a) e x
  exact ⟨y,fun z hz => u (none,⟨z,hz⟩),fun i z hz => u (some i,⟨z,hz⟩)⟩

theorem Aligned.insert (h : Aligned R S) (m : Matches R S f K) (x : A) :
    ∃ g : A ≃ B, (∀ z ∈ K, g z = f z) ∧ Matches R S g (insert x K) := by
  by_cases hx : x ∈ K
  · rw [Finset.insert_eq_of_mem hx]
    exact ⟨f,fun _ _ => rfl,m⟩
  obtain ⟨y,neq,u⟩ := h.next m x
  let g := f.trans (Equiv.swap (f x) y)
  have gx : g x = y := Equiv.swap_apply_left _ _
  have old (z) (hz : z ∈ K) : g z = f z := by
    have d : x ≠ z := fun r => hx (r.symm ▸ hz)
    exact Equiv.swap_apply_of_ne_of_ne (f.injective.ne d.symm) (Ne.symm (mt (neq z hz).mpr d))
  refine ⟨g,old,?_⟩
  intro i a ha₀ b hb₀
  rcases Finset.mem_insert.mp ha₀ with rfl|ha <;>
    rcases Finset.mem_insert.mp hb₀ with rfl|hb
  · exact iff_of_true ((R i).refl _) ((S i).refl _)
  · rw [gx,old b hb]
    exact u i b hb
  · rw [gx,old a ha]
    exact ⟨fun w => (S i).symm ((u i a ha).mp ((R i).symm w)),
      fun w => (R i).symm ((u i a ha).mpr ((S i).symm w))⟩
  rw [old a ha,old b hb]
  exact m i a ha b hb

#print axioms Aligned.leaves
#print axioms Aligned.next
#print axioms Aligned.insert
end
end Graviterra.TreeExtend
