import TetraStereo.Combinatorics.EmptySimplexGenerators

/-! The minimum and maximum in the generator bound are attained. -/

namespace EmptySimplexGenerators

/-- The least length of a generating tuple is also the greatest dimension
of an embedded prime-field vector group. In the trivial group both are zero. -/
theorem attained (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ s : ℕ,
      IsLeast {r : ℕ | ∃ f : Fin r → A, AddSubgroup.closure (Set.range f) = ⊤} s ∧
      IsGreatest {t : ℕ | ∃ p : ℕ, p.Prime ∧
        ∃ g : (Fin t → ZMod p) →+ A, Function.Injective g} s := by
  classical
  letI := Fintype.ofFinite A
  have h : ∃ r : ℕ, ∃ f : Fin r → A, AddSubgroup.closure (Set.range f) = ⊤ := by
    let e := (Fintype.equivFin A).symm
    refine ⟨_, e, top_unique ?_⟩
    exact fun x _ => AddSubgroup.subset_closure (e.surjective x)
  have hs := Nat.find_spec h
  have hmax := (generators_iff A _).mp hs
  refine ⟨Nat.find h, ⟨hs, fun _ he => Nat.find_min' h he⟩, ?_, ?_⟩
  · change ∃ p : ℕ, p.Prime ∧
      ∃ g : (Fin (Nat.find h) → ZMod p) →+ A, Function.Injective g
    cases hk : Nat.find h with
    | zero => exact ⟨2, Nat.prime_two, 0, fun _ _ _ => Subsingleton.elim _ _⟩
    | succ k =>
      by_contra he
      have hsmall : ∃ f : Fin k → A, AddSubgroup.closure (Set.range f) = ⊤ := by
        apply (generators_iff A _).mpr
        intro p hp t g hg
        have hu := hmax p hp t g hg
        by_contra htt
        have ht : t = k + 1 := by omega
        subst t
        exact he ⟨p, hp, g, hg⟩
      have hl := Nat.find_min' h hsmall
      omega
  · rintro t ⟨p, hp, g, hg⟩
    exact hmax p hp t g hg

assert_kernel_only attained

end EmptySimplexGenerators
