import TetraStereo.Combinatorics.CubeAdaptPaths

/-! # Realizing an entire pattern of answers

For finite carriers, matching all positive intersection counts implies
that each complete pattern can be copied, even for infinitely many tests.
A hypothetical failure yields a finite witness, one failed test per point.
-/
namespace Graviterra.TreeExtend
open scoped Classical
noncomputable section
variable {A B I : Type*} [Finite A] [Finite B]

def hits (T : I → A → Prop) (s : Finset I) (x : A) := ∀ i ∈ s, T i x

def cell (T : I → A → Prop) (s t : Finset I) :=
  Nat.card {x : A // hits T s x ∧ ∀ i ∈ t, ¬T i x}

theorem split_cell (T : I → A → Prop) (s t : Finset I) (i : I) :
    cell T (insert i s) t + cell T s (insert i t) = cell T s t := by
  letI := Fintype.ofFinite A
  let U := Finset.univ.filter (fun x => hits T s x ∧ ∀ j ∈ t, ¬T j x)
  have l : U.filter (T i) = Finset.univ.filter (fun x => hits T (insert i s) x ∧
      ∀ j ∈ t, ¬T j x) := by
    ext x
    simp only [U,Finset.mem_filter,hits,Finset.forall_mem_insert]
    tauto
  have r : (U.filter fun x => ¬T i x) = Finset.univ.filter (fun x => hits T s x ∧
      ∀ j ∈ insert i t, ¬T j x) := by
    ext x
    simp only [U,Finset.mem_filter,hits,Finset.forall_mem_insert]
    tauto
  have h := U.card_filter_add_card_filter_not (T i)
  rw [l,r] at h
  simpa only [cell,Nat.card_eq_fintype_card,Fintype.card_subtype] using h

theorem all_cells (T : I → A → Prop) (U : I → B → Prop)
    (h : ∀ s, Nat.card {x // hits T s x} = Nat.card {y // hits U s y})
    (s t : Finset I) : cell T s t = cell U s t := by
  induction t using Finset.induction_on generalizing s with
  | empty => simpa [cell] using h s
  | @insert i t _ ih =>
    exact Nat.add_left_cancel ((split_cell T s t i).trans ((ih s).trans
      ((split_cell U s t i).symm.trans (congrArg (· + cell U s (insert i t))
        (ih (insert i s)).symm))))

theorem answers (T : I → A → Prop) (U : I → B → Prop)
    (h : ∀ s, Nat.card {x // hits T s x} = Nat.card {y // hits U s y})
    (x : A) : ∃ y : B, ∀ i, T i x ↔ U i y := by
  by_contra! fail
  choose bad wrong using fail
  letI := Fintype.ofFinite B
  let s := Finset.univ.image bad
  let p := s.filter (fun i => T i x)
  let n := s.filter (fun i => ¬T i x)
  have pos : 0 < cell T p n := by
    apply Nat.card_pos_iff.mpr
    exact ⟨⟨⟨x,fun _ e => (Finset.mem_filter.mp e).2,
      fun _ e => (Finset.mem_filter.mp e).2⟩⟩,inferInstance⟩
  rw [all_cells T U h] at pos
  obtain ⟨⟨y,l,r⟩⟩ := (Nat.card_pos_iff.mp pos).1
  have m : bad y ∈ s := Finset.mem_image_of_mem bad (Finset.mem_univ y)
  rcases wrong y with ⟨u,v⟩|⟨u,v⟩
  · exact v (l _ (Finset.mem_filter.mpr ⟨m,u⟩))
  exact r _ (Finset.mem_filter.mpr ⟨m,u⟩) v

#print axioms split_cell
#print axioms all_cells
#print axioms answers
end
end Graviterra.TreeExtend
