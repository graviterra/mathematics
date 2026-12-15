import TetraStereo.Combinatorics.EmptySimplexCyclicity
import TetraStereo.Combinatorics.EmptySimplexMixed
import TetraStereo.Combinatorics.EmptySimplexBinary

/-! # Uniform deficits and exact invariant-factor criteria -/
namespace EmptySimplex

variable {n a d k M L t : ℕ}

theorem two_factors_even [NeZero M] [NeZero L] (hd : L ∣ M) (ha : 2 ≤ a) :
    (∃ S : Simplex (2*a+2), Clear S a ∧ Nonempty ((ZMod M × ZMod L) ≃+ ↥S.H)) ↔
    ∀ p : ℕ, p.Prime → p ∣ L → a ≤ p := by
  constructor
  · rintro ⟨S,h,⟨e⟩⟩ p hp hL
    letI := Fact.mk hp
    exact (sharp_even ha).mp ⟨S,h,EmptySimplexMixed.plane hd hL e⟩
  · intro h
    obtain ⟨S,hc,_,he⟩ := EmptySimplexMixed.even hd ha h
    exact ⟨S,hc,he⟩

theorem two_factors_odd [NeZero M] [NeZero L] (hd : L ∣ M) (ha : 2 ≤ a) :
    (∃ S : Simplex (2*a+3), Clear S a ∧ Nonempty ((ZMod M × ZMod L) ≃+ ↥S.H)) ↔
    ∀ p : ℕ, p.Prime → p ∣ L → a ≤ p+1 := by
  constructor
  · rintro ⟨S,h,⟨e⟩⟩ p hp hL
    letI := Fact.mk hp
    exact (sharp_odd ha).mp ⟨S,h,EmptySimplexMixed.plane hd hL e⟩
  · intro h
    obtain ⟨S,hc,_,he⟩ := EmptySimplexMixed.odd hd ha h
    exact ⟨S,hc,he⟩

theorem exists_maximum (d k : ℕ) : ∃ t, Maximum (d+1) (k+1) t := by
  classical
  let P (t : ℕ) := ∃ q : ℕ, q.Prime ∧ Possible (d+1) (k+1) q t
  have hz : P 0 := by
    let S : Simplex (d+1) :=
      { D := 2
        pos := by decide
        H := ⊥
        degree := by simp }
    refine ⟨2,Nat.prime_two,S,(clear_iff S _).mpr ?_,0,
      fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ S.H.zero_mem⟩
    exact fun _ hc hn ↦ (hn hc).elim
  refine ⟨Nat.findGreatest P d,maximum_iff.mpr ⟨?_, Nat.findGreatest_spec (Nat.zero_le _) hz⟩⟩
  intro q hq r h
  letI := Fact.mk hq
  exact Nat.le_findGreatest (rank_iff_safe.mp h).1 ⟨q,hq,h⟩

theorem uniform (hk : 1 ≤ k) (hn : 2*k ≤ d+1) (ht : Maximum (d+1) (k+1) t) :
    Nat.clog 4 ((d+1).choose k) ≤ d-t ∧
    d-t ≤ 2 * Nat.clog 2 ((d+1).choose k) - 1 := by
  obtain ⟨bound,q,hq,h⟩ := maximum_iff.mp ht
  letI := Fact.mk hq
  refine ⟨Nat.clog_le_of_le_pow (all_layers_bound h), ?_⟩
  let m := Nat.clog 2 ((d+1).choose k)
  let r := 2*m-1
  have hb : ((d+1).choose k)^2 < 4*2^r := by
    calc
      _ ≤ (2^m)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _
      _ = 2^(m*2) := (pow_mul _ _ _).symm
      _ < 2^(2+r) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by unfold r; omega)
      _ = 4*2^r := by rw [pow_add]; rfl
  obtain ⟨v,hv⟩ := EmptySimplexBinary.quarter hk hn hb
  change d-t ≤ r
  by_cases hr : r ≤ d
  · have hle := bound 2 Nat.prime_two (d-r) (from_labels hv (by omega))
    omega
  · omega

assert_kernel_only two_factors_even
assert_kernel_only two_factors_odd
assert_kernel_only exists_maximum
assert_kernel_only uniform

end EmptySimplex
