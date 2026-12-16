import TetraStereo.Combinatorics.ShortDescentResult

/-!
# A single auxiliary prime preserving every short row of every restriction

The whole bounded alphabet of label-value pairs is finite. Specialize the
sheet consisting of all realizable rows over that alphabet, including
those on proper subsets. This retains all local constraints needed for
counting, without a bound on how many queries are made afterwards.
-/

namespace Zakharov.Transport
open Short Last Finset EmptySimplexPacking
open scoped Classical

variable {m d p r : ℕ} {K : Type} [Field K]

theorem specialize_all_rows [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (X : Fin m → Fin d → K) (M : ℕ) :
    ∃ q, ∃ pr : Fact q.Prime, M < q ∧ letI := pr; ∃ Y : Fin m → Fin d → ZMod q, RowsTransfer X Y := by
  let b : ℤ := ((2^2685 : ℕ) : ℤ)
  let alphabet := (univ : Finset (Fin m)) ×ˢ (Icc (-b) b)
  let D : Sheet (Fin m) := alphabet.powerset.filter (matchesRow X)
  have hd : matchesSheet X D := fun _ hr => (mem_filter.mp hr).2
  obtain ⟨q,pr,hq,Y,hy⟩ := specialize_sheet hd M
  letI : Fact q.Prime := ⟨pr⟩
  refine ⟨q,⟨pr⟩,hq,Y,?_⟩
  intro H _ f r hb ha
  apply (match_encode Y f r).mp
  apply hy
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(match_encode X f r).mpr ha⟩
  intro a h
  simp only [encode, mem_image] at h
  obtain ⟨i,_,rfl⟩ := h
  refine mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ?_⟩
  change -b ≤ r i ∧ r i ≤ b
  apply abs_le.mp
  rw [Int.abs_eq_natAbs]
  exact Int.ofNat_le.mpr (hb i)

theorem entries_algebraic [Finite K] [Fact p.Prime] [Algebra (ZMod p) K]
    (hp : threshold r < p) {X : Fin m → Fin 5 → K}
    {u : Fin r → K} (hu : Entries X u) :
    ∃ Z : Fin m → Fin 5 → AlgebraicClosure ℚ, RowsTransfer X Z := by
  letI : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  let R := sameIntegers K (AlgebraicClosure ℚ)
  have ok : R.Sound (depth r) := by
    rintro _ _ ⟨z,hz,rfl,rfl⟩
    exact (faithful_prime K (parts hp).2 z hz).trans
      (faithful_zero (AlgebraicClosure ℚ) _ z hz).symm
  obtain ⟨S,os,sub,w,hw⟩ := extend R ok u
  obtain ⟨Y,tr,_⟩ := move_entries S hu hw
    (fun z hz => sub _ _ ⟨z,by simpa only [height,pow_zero,mul_one] using hz,rfl,rfl⟩) os
  exact ⟨Y,tr⟩

theorem auxiliary_prime [Finite K] [Fact p.Prime] [Algebra (ZMod p) K]
    (hp : threshold r < p) (lo : 2 ≤ m) (hi : m ≤ 126)
    {X : Fin m → Fin 5 → K} (h : Readout p X)
    {u : Fin r → K} (hu : Entries X u) (M : ℕ) :
    ∃ q, ∃ pr : Fact q.Prime, M < q ∧ 2^1048576 < q ∧ letI := pr;
      ∃ Y : Fin m → Fin 5 → ZMod q, Hollow q Y ∧ RowsTransfer X Y := by
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr lo
  obtain ⟨T,ht⟩ := tree_of_readout (parts hp).1 (by simpa) h
  obtain ⟨Z,tr⟩ := entries_algebraic hp hu
  obtain ⟨q,pr,big,Y,ty⟩ := specialize_all_rows Z (max M (2^1048576))
  letI : Fact q.Prime := pr
  have hq := (max_lt_iff.mp big).2
  have t : RowsTransfer X Y := fun H _ f r hb he => ty H f r hb (tr H f r hb he)
  exact ⟨q,pr,(max_lt_iff.mp big).1,hq,Y,
    T.hollow Y (t.fit T le_rfl id ht) (by decide) (small_cost_prime hq (by decide)),t⟩

assert_kernel_only specialize_all_rows
assert_kernel_only entries_algebraic
assert_kernel_only auxiliary_prime
#print axioms Zakharov.Transport.auxiliary_prime
end Zakharov.Transport
