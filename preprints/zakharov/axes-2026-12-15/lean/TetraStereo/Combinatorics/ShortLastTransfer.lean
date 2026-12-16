import TetraStereo.Combinatorics.ShortLastFrame
import TetraStereo.Combinatorics.SmallLinearLift
import TetraStereo.Combinatorics.ShortHeight

/-!
# A common integer model when all but one direction are short

The prescribed bounded axes need not be a terminal test or come from
a particular tree. They need only be independent modulo constants.
The proof works in either characteristic, even on deficient supports.
-/

namespace Zakharov.Last
open Short ShortDimension EmptySimplexPacking
open scoped Classical

variable {ι K : Type} [Fintype ι] [Field K] {d p t : ℕ}

def HasFrame (X : ι → Fin (d+1) → K) : Prop :=
  ∃ A : Matrix (Fin (d+1)) ι ℤ, (∀ i, A 0 i = 1) ∧
    LinearIndependent K (A.map (Int.castRingHom K)).row ∧
    (∀ j, affine X (A.row j)) ∧ (∀ i j, (coords A i j).natAbs ≤ 2^894)

def small (X : Configuration ι (d+1)) : Prop :=
  (∀ i, (X i 0).natAbs ≤ 2^1005280) ∧ ∀ i (j : Fin d), (X i j.succ).natAbs ≤ 2^894

omit [Fintype ι] in
theorem from_rows (X : ι → Fin (d+1) → K) (hd : d ≤ 4)
    {A : Matrix (Fin (t+1)) ι ℤ} (ha : Rows 126 A) (ht : d ≤ t)
    (hi : LinearIndependent K (A.map (Int.castRingHom K)).row)
    (hf : ∀ i, affine X (A.row i)) : HasFrame X := by
  let e := Fin.castLEEmb (Nat.succ_le_succ ht)
  let B := A.submatrix e id
  refine ⟨B,ha.one,hi.comp e e.injective,fun i => hf (e i),fun i j => ?_⟩
  have hb : cap 126 3 ≤ 2^894 := by decide +kernel
  have hle : j.val ≤ 3 := by omega
  exact (ha.small (Fin.castLE ht j) i).trans
    ((box_mono le_rfl (cost_mono (by decide : 0 < 126) hle)).trans hb)

/-- Replace the entire configuration, preserving the tests at every level
of the original tree and all the chosen coordinate values. -/
theorem compress {X : ι → Fin (d+1) → K} (hd : d ≤ 4) (h : HasFrame X)
    (T : Tree 126 (d+1) ι) (ht : T.fits X) (hK : faithful K)
    (s : ∀ x : ι → K, ∃ y : ι → ℤ, same x (fun i => (y i : ℚ)) ∧
      ∀ i, (y i).natAbs ≤ 2^1005280) :
    ∃ Y : Configuration ι (d+1), small Y ∧ T.fits (fun i j => (Y i j : ℚ)) ∧
      UnitConfig Y := by
  obtain ⟨A,ho,hi,hf,hb⟩ := h
  obtain ⟨x,hx⟩ := frame A X ho hi hf
  obtain ⟨y,hy,hs⟩ := s x
  let Y (i : ι) : Fin (d+1) → ℤ := Fin.cons (y i) (coords A i)
  have he : (fun i j => (Y i j : ℚ)) = point (coords A) (fun i => (y i : ℚ)) := by
    funext i j
    cases j using Fin.cases <;> rfl
  have ht' : T.fits (fun i j => (Y i j : ℚ)) := by
    rw [he]
    exact (hy.fits hK _ hd hb T (Nat.succ_le_succ hd)).mp (change T hx ht)
  exact ⟨Y,⟨hs,hb⟩,ht',T.unit Y ht'⟩

theorem compress_rational [Nontrivial ι] {X : Configuration ι (d+1)}
    (hd : d ≤ 4) (hn : Fintype.card ι ≤ 126) (hx : UnitConfig X)
    (hf : HasFrame (fun i j => (X i j : ℚ))) :
    ∃ Y : Configuration ι (d+1), small Y ∧ UnitConfig Y := by
  obtain ⟨T,ht⟩ := rational_tree hx hn
  have htq : faithful ℚ := fun _ _ => Int.cast_eq_zero
  obtain ⟨Y,hY,_,hy⟩ := compress hd hf T ht htq (sparsify hn)
  exact ⟨Y,hY,hy⟩

theorem power {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide) h

theorem cost_lt (hd : d ≤ 4) (hp : 2^1048576 < p) : cost 126 (d+1+1) < p := by
  have h : cost 126 6 < 2^12074 := by decide +kernel
  exact (cost_mono (by decide : 0 < 126) (show d+1+1 ≤ 6 by omega)).trans_lt
    (h.trans ((power (by decide : 12074 ≤ 1048576)).trans_lt hp))

theorem compress_prime [Fact p.Prime] [Nontrivial ι] {X : ι → Fin (d+1) → ZMod p}
    (hd : d ≤ 4) (hn : Fintype.card ι ≤ 126) (hp : 2^1048576 < p)
    (hx : Hollow p X) (hf : HasFrame X) :
    ∃ Y : Configuration ι (d+1), small Y ∧ UnitConfig Y := by
  obtain ⟨T,ht⟩ := prime_tree hx hn (cost_lt hd hp)
  have hK : faithful (ZMod p) := by
    intro a ha
    refine ⟨fun h => ?_,fun h => h ▸ Int.cast_zero⟩
    by_contra ne
    have le := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    exact ((ha.trans (power (by decide : 20000 ≤ 1048576))).trans_lt hp).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) le)
  obtain ⟨Y,hY,_,hy⟩ := compress hd hf T ht hK (lift hn hp)
  exact ⟨Y,hY,hy⟩

omit [Fintype ι] in
private theorem axes {a b : ℕ} [Fact p.Prime] {X : Configuration ι (d+1)}
    (h₀ : ∀ i, (X i 0).natAbs ≤ 2^a) (h₁ : ∀ i (j : Fin d), (X i j.succ).natAbs ≤ 2^b)
    (hx : UnitConfig X) (hd : d ≤ 4) (hp : 2^(10 + (a+b*d)) < p) :
    Hollow p (Zakharov.reduce p X) := by
  let heights : Fin (d+1) → ℕ := Fin.cons (2^a) (fun _ => 2^b)
  apply good_axes hx heights
  · intro j
    cases j using Fin.cases with
    | zero => exact Nat.one_le_pow a _ (by decide : 0 < 2)
    | succ j => exact Nat.one_le_pow b _ (by decide : 0 < 2)
  · intro i j
    cases j using Fin.cases with
    | zero => exact h₀ i
    | succ j => exact h₁ i j
  · refine lt_of_le_of_lt ?_ hp
    rw [Fin.prod_univ_succ]
    change (d+1+1).factorial * (2^a * ∏ _ : Fin d, (2:ℕ)^b) ≤ _
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,← pow_add]
    have hc : (d+1+1).factorial ≤ 2^10 :=
      (Nat.factorial_le (show d+1+1 ≤ 6 by omega)).trans (by decide)
    rw [pow_add 2 10]
    exact Nat.mul_le_mul_right _ hc

omit [Fintype ι] in
/-- The free coordinate is charged once in the determinant estimate. -/
theorem small.reduce [Fact p.Prime] {X : Configuration ι (d+1)}
    (h : small X) (hx : UnitConfig X) (hd : d ≤ 4) (hp : 2^1048576 < p) :
    Hollow p (Zakharov.reduce p X) :=
  axes (a := 1005280) (b := 894) h.1 h.2 hx hd ((power (by omega)).trans_lt hp)

assert_kernel_only from_rows
assert_kernel_only compress
assert_kernel_only compress_rational
assert_kernel_only compress_prime
assert_kernel_only small.reduce
end Zakharov.Last
