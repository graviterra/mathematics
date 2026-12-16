import TetraStereo.Combinatorics.ShortLastTransfer

/-!
# Pulling short affine dependences back from the integer model

The prescribed integral rows remain exact. The extra coordinate only
retains short zero tests. A relation whose coefficients sum to zero
then holds on every affine reading of the completed frame, in particular
on every coordinate of the original configuration. No global affine
equivalence of the two configurations is required.
-/

namespace Zakharov.Last
open Short ShortDimension EmptySimplexPacking Finset

variable {ι K : Type} [Field K] {d p k : ℕ}

/-- The labels in a test may repeat. The conclusion goes from the
integer model to the input, including when the input has deficient rank. -/
def ShortRelations (Y : Configuration ι d) (X : ι → Fin d → K) : Prop :=
  ∀ k ≤ 7, ∀ f : Fin k → ι, ∀ c : Fin k → ℤ, (∀ i, (c i).natAbs ≤ 2^7170) →
    (∑ i, c i) = 0 → (∀ j, ∑ i, c i * Y (f i) j = 0) →
    ∀ j, ∑ i, (c i : K) * X (f i) j = 0

private theorem relation_pull {X Z : ι → Fin d → K}
    (hx : LinearMap.range (ev X) ≤ LinearMap.range (ev Z))
    (f : Fin k → ι) (c : Fin k → K) (hc : ∑ i, c i = 0)
    (hz : ∀ j, ∑ i, c i * Z (f i) j = 0) (j : Fin d) :
    ∑ i, c i * X (f i) j = 0 := by
  have hj : (fun i => X i j) ∈ LinearMap.range (ev X) := by
    refine ⟨(0, Pi.single j 1), ?_⟩
    funext i
    simp [ev, Pi.single_apply, ite_mul]
  obtain ⟨⟨a,u⟩,he⟩ := hx hj
  have eq (i : ι) : X i j = a + ∑ l, u l * Z i l := congrFun he.symm i
  have swap (i : Fin k) (l : Fin d) :
      c i * (u l * Z (f i) l) = u l * (c i * Z (f i) l) := mul_left_comm _ _ _
  simp only [eq, mul_add, sum_add_distrib, ← sum_mul, hc, zero_mul, zero_add, mul_sum, swap]
  rw [sum_comm]
  simp only [← mul_sum, hz, mul_zero, sum_const_zero]

theorem same.relations {X : ι → Fin (d+1) → K} {P : Configuration ι d}
    {x : ι → K} {y : ι → ℤ} (hy : same x (fun i => (y i : ℚ)))
    (hx : LinearMap.range (ev X) ≤ LinearMap.range (ev (point P x))) :
    ShortRelations (fun i => Fin.cons (y i) (P i)) X := by
  intro k hk f c hc hs hY
  apply relation_pull hx f (fun i => (c i : K)) (by rw [← Int.cast_sum, hs, Int.cast_zero])
  intro j
  cases j using Fin.cases with
  | zero =>
    have h : ∑ i, c i * y (f i) = 0 := hY 0
    apply (hy k hk f c hc).mpr
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using congrArg (Int.cast (R := ℚ)) h
  | succ j =>
    have h : ∑ i, c i * P (f i) j = 0 := hY j.succ
    change ∑ i, (c i : K) * (P (f i) j : K) = 0
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using congrArg (Int.cast (R := K)) h

/-- A single integer model carries every sufficiently short affine reading. -/
def LiftsRows (Y : Configuration ι d) (X : ι → Fin d → K) : Prop :=
  ∀ r : Row ι, affine X r → (∀ i, (r i).natAbs ≤ 2^2685) →
    affine (fun i j => (Y i j : ℚ)) r

variable [Fintype ι] [Nontrivial ι] [Fact p.Prime]

/-- Choose the bounded affine readings before lifting. Every prescribed
coordinate appears unchanged, in the specified order, after the free one. -/
theorem compress_prime_data {X : ι → Fin (d+1) → ZMod p}
    (hd : d ≤ 4) (hn : Fintype.card ι ≤ 126) (hp : 2^1048576 < p)
    (hx : Hollow p X) (A : Matrix (Fin (d+1)) ι ℤ) (ho : ∀ i, A 0 i = 1)
    (hi : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row)
    (hf : ∀ j, affine X (A.row j)) (hb : ∀ i j, (coords A i j).natAbs ≤ 2^894) :
    ∃ Y : Configuration ι (d+1), small Y ∧ UnitConfig Y ∧
      ShortRelations Y X ∧ LiftsRows Y X ∧ ∀ i (j : Fin d), Y i j.succ = coords A i j := by
  obtain ⟨T,ht⟩ := prime_tree hx hn (cost_lt hd hp)
  have hK : faithful (ZMod p) := by
    intro a ha
    refine ⟨fun h => ?_,fun h => h ▸ Int.cast_zero⟩
    by_contra ne
    have le := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    exact ((ha.trans (power (by decide : 20000 ≤ 1048576))).trans_lt hp).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) le)
  obtain ⟨x,hx'⟩ := frame A X ho hi hf
  obtain ⟨y,hy,hs⟩ := lift hn hp x
  let Y (i : ι) : Fin (d+1) → ℤ := Fin.cons (y i) (coords A i)
  have he : (fun i j => (Y i j : ℚ)) = point (coords A) (fun i => (y i : ℚ)) := by
    funext i j
    cases j using Fin.cases <;> rfl
  have ht' : T.fits (fun i j => (Y i j : ℚ)) := by
    rw [he]
    exact (hy.fits hK _ hd hb T (Nat.succ_le_succ hd)).mp (change T hx' ht)
  refine ⟨Y,⟨hs,hb⟩,T.unit Y ht',hy.relations hx',?_,fun _ _ => rfl⟩
  intro r hr hbound
  rw [he]
  apply (hy.affine_iff hK _ hd hb _ hbound).mp
  obtain ⟨a,u,hu⟩ := hr
  obtain ⟨⟨a',u'⟩,eq⟩ := hx' (show ev X (a,u) ∈ LinearMap.range (ev X) from ⟨_,rfl⟩)
  exact ⟨a',u',fun i => (hu i).trans (congrFun eq.symm i)⟩

theorem compress_prime_frame {X : ι → Fin (d+1) → ZMod p}
    (hd : d ≤ 4) (hn : Fintype.card ι ≤ 126) (hp : 2^1048576 < p)
    (hx : Hollow p X) (A : Matrix (Fin (d+1)) ι ℤ) (ho : ∀ i, A 0 i = 1)
    (hi : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row)
    (hf : ∀ j, affine X (A.row j)) (hb : ∀ i j, (coords A i j).natAbs ≤ 2^894) :
    ∃ Y : Configuration ι (d+1), small Y ∧ UnitConfig Y ∧
      ShortRelations Y X ∧ ∀ i (j : Fin d), Y i j.succ = coords A i j := by
  obtain ⟨Y,hY,hu,hr,_,hs⟩ := compress_prime_data hd hn hp hx A ho hi hf hb
  exact ⟨Y,hY,hu,hr,hs⟩

theorem compress_prime_relations {X : ι → Fin (d+1) → ZMod p}
    (hd : d ≤ 4) (hn : Fintype.card ι ≤ 126) (hp : 2^1048576 < p)
    (hx : Hollow p X) (hf : HasFrame X) :
    ∃ Y : Configuration ι (d+1), small Y ∧ UnitConfig Y ∧ ShortRelations Y X := by
  obtain ⟨A,ho,hi,ha,hb⟩ := hf
  obtain ⟨Y,hY,hu,hr,_⟩ := compress_prime_frame hd hn hp hx A ho hi ha hb
  exact ⟨Y,hY,hu,hr⟩

assert_kernel_only same.relations
assert_kernel_only compress_prime_data
assert_kernel_only compress_prime_frame
assert_kernel_only compress_prime_relations

end Zakharov.Last
