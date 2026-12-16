import TetraStereo.Combinatorics.LiftSectionPrime
import TetraStereo.Combinatorics.LiftSectionTransfer

/-! # One rational section for every private site

All carriers are handled by the same section, with no bound on the number
of sites. The reduction prime may depend on the relation tested. The
section and the corrections take values over the rationals.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction Module
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {κ : Type}
  {z : κ → Fin 5 → ℤ} {F : κ → Finset (Fin n)}

theorem quartic_rational_independent {X : Configuration (Fin n) 5}
    (hu : UnitConfig X) (hn : 42 < n) :
    LinearIndependent ℚ (fun i => rationalColumn (X i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  obtain ⟨N,hN⟩ := eventual_reduction hu
  obtain ⟨_,u,_,_,kill,keep⟩ := rationalColumn.specialize hw
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N + (∑ j, (u j).natAbs) + 1)
  letI := Fact.mk pr
  apply (keep p (by omega) i).mp
  by_contra ne
  exact hn.not_ge (MomentFive.relation_bound (hN p (by omega) pr) (kill p)
    (fun e => ne (congrFun e i)))

abbrev vertexColumn (b : Fin 5 → Row (Fin n)) (i : Fin n) :=
  rationalColumn (fun j => b j i)

theorem quartic_quotient_dim (hu : UnitConfig (fun i j => b j i)) (hn : 42 < n) :
    finrank ℚ ((Tests 5 → ℚ) ⧸ Submodule.span ℚ (Set.range (vertexColumn b))) = 126 - n := by
  have h := (Submodule.span ℚ (Set.range (vertexColumn b))).finrank_quotient_add_finrank
  have ind : LinearIndependent ℚ (vertexColumn b) := quartic_rational_independent hu hn
  rw [finrank_span_eq_card ind,Fintype.card_fin,quartic_dim] at h
  omega

theorem private_local_read (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 113 ≤ n) (sites : ∀ j, Site b (F j) (z j)) :
    LocalRead ℚ 2 (vertexColumn b) (rationalColumn ∘ z) F := by
  intro i α _ small a off w c rel
  let u := Sum.elim w (fun j => -c j)
  let X := Sum.elim (fun i j => b j i) (z ∘ a)
  have eq : ∑ t, u t • rationalColumn (X t) = 0 := by
    simp only [Fintype.sum_sum_type,u,X,Sum.elim_inl,Sum.elim_inr,neg_smul,sum_neg_distrib]
    rw [← sub_eq_add_neg]
    exact sub_eq_zero.mpr rel
  obtain ⟨N,hN⟩ := eventual_reduction hu
  obtain ⟨_,v,_,_,kill,keep⟩ := rationalColumn.specialize eq
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N + (∑ j, (v j).natAbs) + 4)
  letI := Fact.mk pr
  have he : reduce p X = marked (cloud p b) (z ∘ a) := by
    funext t
    cases t <;> rfl
  have kill' := kill p
  rw [he] at kill'
  exact (keep p (by omega) (.inl i)).mp
    (local_three_weights (by omega) ho (hN p (by omega) pr) hn
      (fun j => sites (a j)) small kill' i off)

theorem private_section (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (sites : ∀ j, Site b (F j) (z j)) :
    SupportedSection ℚ (vertexColumn b) (rationalColumn ∘ z) F := by
  refine simultaneous_section (quartic_rational_independent hu (by omega)) ?_
    (private_local_read ho hu (by omega) sites)
  rw [quartic_dim,Fintype.card_fin]
  omega

assert_kernel_only quartic_rational_independent
assert_kernel_only quartic_quotient_dim
assert_kernel_only private_local_read
assert_kernel_only private_section
#print axioms Zakharov.Lattice.private_section
end Zakharov.Lattice
