import TetraStereo.Combinatorics.GridLift

/-! Realize the original three-coordinate experiment on any three
distinct axes of a finite chart, including both signs. -/
namespace Graviterra.GridMetric
open BorrowedBit SignedOrbit SignedSelection RankForcing RankForcing.Table
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι ↪ ℕ)

private lemma threePlaces {x y z : ℕ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ e : ℕ ↪ ℕ, e 0 = x ∧ e 1 = y ∧ e 2 = z := by
  let p := Equiv.swap 0 x
  have a : p 0 = x := Equiv.swap_apply_left _ _
  let q : Equiv.Perm ℕ := Equiv.swap (p 1) y * p
  have b : q 0 = x := by
    change Equiv.swap (p 1) y (p 0) = x
    rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne (by decide)) (by rwa [a]),a]
  have c : q 1 = y := Equiv.swap_apply_left _ _
  refine ⟨(Equiv.swap (q 2) z * q).toEmbedding,?_,?_,Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (q 2) z (q 0) = x
    rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne (by decide)) (by rwa [b]),b]
  change Equiv.swap (q 2) z (q 1) = y
  rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne (by decide)) (by rwa [c]),c]

private lemma threeAction {a b t : ι} (p : Equiv.Perm (Bits ι))
    (ep : ∀ x, p x = BorrowedBit.gate [a,b] t x) (x : World) (i : ℕ) :
    (lifted u p).val x i =
      if i = u t ∧ x (u a) = true ∧ x (u b) = true then !(x i) else x i := by
  by_cases e : ∃ j, u j = i
  · obtain ⟨j,rfl⟩ := e
    rw [lifted_at,ep]
    by_cases h : j = t
    · subst j
      simp only [atTarget,cons,nil,Function.comp_apply]
      cases x (u a) <;> cases x (u b) <;> cases x (u t) <;> simp
    rw [off h,if_neg (fun k => h (u.injective k.1))]
    rfl
  have d := not_exists.mp e
  rw [lifted_out _ _ _ d,if_neg (fun k => d t k.1.symm)]

lemma threeConjugate {a b t : ι} (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)
    (p : Equiv.Perm (Bits ι)) (ep : ∀ x, p x = BorrowedBit.gate [a,b] t x) :
    ∃ g : SignedOrbit.Perm, lifted u p * g = g * SignedOrbit.gate ∧
      ∀ s, rename g (mark 0 s 0) = mark (u a) s 0 ∧
        rename g (mark 1 s 0) = mark (u b) s 0 ∧
        rename g (mark 2 s 0) = mark (u t) s 0 := by
  obtain ⟨e,ha,hb,ht⟩ := threePlaces (u.injective.ne ab) (u.injective.ne at') (u.injective.ne bt)
  obtain ⟨g,hg⟩ := Seed.plant_exists e source
  have z : 0 ∈ source := by decide
  have o : 1 ∈ source := by decide
  have w : 2 ∈ source := by decide
  refine ⟨g,?_,fun s => ?_⟩
  · apply Subtype.ext
    apply Equiv.ext
    intro x
    change (lifted u p).val (g.val x) = g.val (SignedOrbit.gate.val x)
    funext k
    rw [threeAction u p ep,← ha,← hb,← ht,Seed.plant_bit hg x z,Seed.plant_bit hg x o]
    by_cases d : k ∈ source.map e
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp d
      rw [Seed.plant_bit hg x hj,Seed.plant_bit hg _ hj,gate_apply]
      simp only [e.injective.eq_iff]
    have ne : k ≠ e 2 := fun v => d (Finset.mem_map.mpr ⟨2,w,v.symm⟩)
    simp only [ne,false_and,if_false]
    exact (hg.rest _ _).mp (fun i hi => (gate_within.1.outside x i hi).symm) k d
  rw [← Seed.embed_eq (mark_supported z _ _) hg,← Seed.embed_eq (mark_supported o _ _) hg,
    ← Seed.embed_eq (mark_supported w _ _) hg,Seed.embed_mark,Seed.embed_mark,Seed.embed_mark,
    ha,hb,ht]
  exact ⟨rfl,rfl,rfl⟩

#print axioms threeConjugate
end
end Graviterra.GridMetric
