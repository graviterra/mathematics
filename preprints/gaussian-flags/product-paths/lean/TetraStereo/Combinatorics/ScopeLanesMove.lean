import TetraStereo.Combinatorics.ProductSupport
import TetraStereo.Combinatorics.LossGridBlocks

/-! # One lane assignment for all padded projections of a pair

The alphabet bijection, product motion and two lane embeddings are
chosen before either of the two input paths. They therefore remain
the same across all columns of a matrix test.
-/
namespace Graviterra.Scope
open CubeAdapt LossGrid LossGrid.Join GridMetric Passage Radix Fintype RankForcing
noncomputable section
variable {S : SignedSelection.Rules} (h : SignedSelection.Output S) (c : Clock)
local notation "Y" => Family.series (universeOf h)

section
variable (A : Bool → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ∀ k, Fin (c.width k (card (∀ i, A i))) ↪ ℕ)

/-- Both rows move via the very same permutation. -/
theorem rows_to_lanes :
    ∃ σ : Term.rankPermutations (Y).target,
      (∀ {P : ℝ → Setoid (A false)} (p : Path P),
        act σ (reading h c (row c A u false) p) = reading h c (lane (A := A false) c 0) p) ∧
      (∀ {Q : ℝ → Setoid (A true)} (q : Path Q),
        act σ (reading h c (row c A u true) q) = reading h c (lane (A := A true) c 1) q) := by
  let v := fun i => lane (A := A i) c i.toNat
  have dis (k : ℕ) : Pairwise fun i j => Disjoint (Finset.univ.map (v i k))
      (Finset.univ.map (v j k)) := by
    intro i j ne
    refine Finset.disjoint_left.mpr fun z a b => ?_
    obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp a
    obtain ⟨s,_,eq⟩ := Finset.mem_map.mp b
    change Nat.pair j.toNat s.val = Nat.pair i.toNat r.val at eq
    have w : j.toNat = i.toNat := (Nat.pair_eq_pair.mp eq).1
    have inj : Function.Injective Bool.toNat := by
      intro a b; cases a <;> cases b <;> decide
    exact ne (inj w.symm)
  obtain ⟨σ,m⟩ := relocate h c A (row c A u) v (disjoint c A u) dis
  refine ⟨σ,?_,?_⟩
  · intro P p
    have t : ∀ i, Path (both A P (zeroPath (A true)) i) := by
      intro i; cases i; exact p; exact zero_path _
    have z := m t [false]
    simp only [sampleSum_read,Sample.sumList,right_zero] at z
    exact z
  intro Q q
  have t : ∀ i, Path (both A (zeroPath (A false)) Q i) := by
    intro i; cases i; exact zero_path _; exact q
  have z := m t [true]
  simp only [sampleSum_read,Sample.sumList,right_zero] at z
  exact z
end


variable {T X B : Type} [Fintype T] [Nonempty T] [Fintype X] [Nonempty X]
    [Fintype B] [Nonempty B] (e : T ≃ X × B)
    (u : ∀ k, Fin (c.width k (card T)) ↪ ℕ)

/-- A single rank action works simultaneously for all paths on both sides. -/
theorem split_lanes :
    ∃ σ : Term.rankPermutations (Y).target,
      (∀ {L : ℝ → Setoid T} {P : ℝ → Setoid X} (l : Path L) (p : Path P),
        (∀ a x y, (L a).r x y ↔ (P a).r (e x).1 (e y).1 ∧ (a ≤ 0 → (e x).2 = (e y).2)) →
        act σ (reading h c u l) = reading h c (lane (A := X) c 0) p) ∧
      (∀ {R : ℝ → Setoid T} {Q : ℝ → Setoid B} (r : Path R) (q : Path Q),
        (∀ a x y, (R a).r x y ↔ (a ≤ 0 → (e x).1 = (e y).1) ∧ (Q a).r (e x).2 (e y).2) →
        act σ (reading h c u r) = reading h c (lane (A := B) c 1) q) := by
  let v := naturalBits c (∀ i, axes X B i)
  obtain ⟨σ,m⟩ := equiv_any h c u v (separatePair e)
  obtain ⟨τ,left,right⟩ := rows_to_lanes h c (axes X B) v
  refine ⟨τ * (Sample.action h (Join.move (A := axes X B) c v) * σ),?_,?_⟩
  · intro L P l p rel
    have el := m l (couple (axes X B) p (zero_path _)) (by
      intro a x y; rw [split_rule,zero_rel,rel])
    rw [act_mul,act_mul,el,first_read]
    exact left p
  intro R Q r q rel
  have er := m r (couple (axes X B) (zero_path _) q) (by
    intro a x y; rw [split_rule,zero_rel,rel])
  rw [act_mul,act_mul,er,second_read]
  exact right q

#print axioms rows_to_lanes
#print axioms split_lanes
end
end Graviterra.Scope
