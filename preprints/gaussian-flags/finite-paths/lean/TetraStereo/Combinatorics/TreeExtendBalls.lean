import TetraStereo.Combinatorics.TreeExtendPattern

/-! # The finest positive query determines the entire intersection

A nonempty list of balls in a chain either has empty intersection or
intersects in a finest ball. The centers decide which alternative occurs.
Consequently preserving their mutual answers suffices to copy the
complete set of answers of any further point.
-/
namespace Graviterra.TreeExtend
open scoped Classical
noncomputable section
variable {A B I : Type*} {R : I → Setoid A} {S : I → Setoid B}

structure Aligned (R : I → Setoid A) (S : I → Setoid B) : Prop where
  size : Nat.card A = Nat.card B
  nested : ∀ i j, (R i ≤ R j ∧ S i ≤ S j) ∨ (R j ≤ R i ∧ S j ≤ S i)
  balls : ∀ i x y, Nat.card {z // (R i).r z x} = Nat.card {z // (S i).r z y}

lemma Aligned.finest (h : Aligned R S) (s : Finset I) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, R i ≤ R j ∧ S i ≤ S j := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert k s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact ⟨k,by simp,by simp⟩
    obtain ⟨i,hi,m⟩ := ih ne
    rcases h.nested i k with p|p
    · refine ⟨i,Finset.mem_insert_of_mem hi,?_⟩
      rw [Finset.forall_mem_insert]
      exact ⟨p,m⟩
    refine ⟨k,Finset.mem_insert_self _ _,?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨⟨le_rfl,le_rfl⟩,fun j hj =>
      ⟨p.1.trans (m j hj).1,p.2.trans (m j hj).2⟩⟩

def ball (R : I → Setoid A) (a : I → A) (i : I) (x : A) := (R i).r x (a i)

theorem intersection (R : I → Setoid A) (a : I → A) (s : Finset I)
    {i : I} (hi : i ∈ s) (m : ∀ j ∈ s, R i ≤ R j) :
    Nat.card {x // hits (ball R a) s x} =
    if hits (ball R a) s (a i) then Nat.card {x // (R i).r x (a i)} else 0 := by
  have eq (x : A) : hits (ball R a) s x ↔ (R i).r x (a i) ∧ hits (ball R a) s (a i) := by
    refine ⟨fun p => ⟨p i hi,?_⟩,?_⟩
    · exact fun j hj => (R j).trans ((R j).symm (m j hj (p i hi))) (p j hj)
    exact fun ⟨e,p⟩ j hj => (R j).trans (m j hj e) (p j hj)
  split
  next p => exact Nat.card_congr (Equiv.subtypeEquivRight fun x =>
    (eq x).trans (and_iff_left p))
  next p =>
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x => p ((eq x.val).mp x.property).2⟩)

theorem Aligned.pattern (h : Aligned R S) {a : I → A} {b : I → B}
    (same : ∀ i j, (R j).r (a i) (a j) ↔ (S j).r (b i) (b j))
    (s : Finset I) :
    Nat.card {x // hits (ball R a) s x} = Nat.card {y // hits (ball S b) s y} := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simpa [hits,Nat.card_subtype_true] using h.size
  obtain ⟨i,hi,m⟩ := h.finest s ne
  have e : hits (ball R a) s (a i) ↔ hits (ball S b) s (b i) :=
    forall_congr' fun j => forall_congr' fun _ => same i j
  rw [intersection R a s hi (fun j p => (m j p).1),
    intersection S b s hi (fun j p => (m j p).2),if_congr e (h.balls i _ _) rfl]

theorem Aligned.copy [Finite A] [Finite B] (h : Aligned R S) {a : I → A} {b : I → B}
    (same : ∀ i j, (R j).r (a i) (a j) ↔ (S j).r (b i) (b j))
    (x : A) : ∃ y : B, ∀ i, (R i).r x (a i) ↔ (S i).r y (b i) :=
  answers _ _ (h.pattern same) x

#print axioms Aligned.finest
#print axioms intersection
#print axioms Aligned.pattern
#print axioms Aligned.copy
end
end Graviterra.TreeExtend
