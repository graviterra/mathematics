import TetraStereo.Combinatorics.ShortExactBinaryFinish
import TetraStereo.Combinatorics.ShortExactCapsModelsLift
import TetraStereo.Combinatorics.ShortExactCapsModelsPyramid

/-!
# An explicit two-sided stabilization threshold in dimension five

Transfer one local array to a prime-field hollow array while keeping
all bounded integer readings on every restriction. The common terminal
chart is triangular, pyramidal or simplicial. Each case excludes an
excess over the prime-field maximum. A new array may realize that
maximum, even when the given array cannot be read globally.
-/
namespace Zakharov.Transport
open Last EmptySimplexPacking
variable {m p q : ℕ}

theorem joint_bound [Fact p.Prime] [Fact q.Prime]
    {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]
    (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126)
    {X : Fin m → Fin 5 → K} {Y : Fin m → Fin 5 → ZMod q}
    (hx : Readout p X) (hy : Hollow q Y) (tr : RowsTransfer X Y) :
    m ≤ weak p 5 := by
  by_contra! gap
  have low := (five_lower hp).trans_lt gap
  obtain ⟨lo,large⟩ := max_lt_iff.mp low
  have bound : 3 * 2 ^ m < p :=
    (Nat.mul_le_mul_left 3 (Last.power hi)).trans_lt
      ((by decide +kernel : 3 * (2:ℕ)^126 ≤ 2^128).trans_lt
        ((Last.power (by decide : 128 ≤ 1048576)).trans_lt hp))
  have plane (h : JointPlane p q m K) : False := by
    obtain ⟨_,_,B,Z,W,k,caps,hz,hw,ht,no,small⟩ := Trio.plane_size hp hq lo large hi gap h
    exact gap.not_ge (Trio.finish hp hq hi caps.1 hz hw ht no small)
  obtain ⟨t,rank,A,hr,hs,_⟩ := joint_root hp hq lo large hi hx (barrier bound hx gap) hy tr
  rcases rank with rfl|rfl
  · exact plane (joint_plane_two hp hq lo large hx hy tr hr)
  obtain ⟨b,_,hg,gen,proj|cov⟩ := joint_spatial hq lo hy hs
  · exact plane (joint_plane_three hp hq lo large hx hy tr hr hg gen proj)
  obtain ⟨P,Z,W,mem,_,fl,hz,hw,ht⟩ := joint_spatial_models hp hq lo large hx hy tr hr hg gen cov
  rcases mem with seven|nine
  · exact model_seven_false hp hq lo large hi gap hz hw ht fl seven
  · exact model_nine_false hp hq lo large hi gap hz hw ht fl nine

/- One of the parameter steps promotes constants of height 2^5370.
This lets us apply the 127-label impossibility test without enlarging
the original budget of free entries. -/
theorem entry_bound {k : ℕ} [Fact p.Prime] {K : Type} [Field K] [Finite K]
    [Algebra (ZMod p) K] (hp : threshold (k+1) < p)
    {X : Fin m → Fin 5 → K} (hx : Readout p X)
    {u : Fin (k+1) → K} (hu : Entries X u) : m ≤ 126 := by
  by_contra! bad
  let f := Fin.castLEEmb (show 127 ≤ m from bad)
  obtain ⟨T,ht⟩ := tree_127 (parts hp).1 (hx.restrict f)
  letI : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  let R := sameIntegers K (AlgebraicClosure ℚ)
  have ok : R.Sound (depth (k+1)) := by
    rintro _ _ ⟨z,hz,rfl,rfl⟩
    exact (faithful_prime K (parts hp).2 z hz).trans Int.cast_eq_zero.symm
  obtain ⟨S,os,sub,w,hw⟩ := extended R ok u
  have number (z : ℤ) (hz : z.natAbs ≤ 2^5370) :
      S.rel 0 (z : K) (z : AlgebraicClosure ℚ) :=
    sub _ _ ⟨z,by simpa only [height,pow_one,show 2685 * 2 = 5370 by decide] using hz,rfl,rfl⟩
  have entry (i : Fin 127) (j : Fin 5) :
      ∃ y : AlgebraicClosure ℚ, S.rel 0 ((X ∘ f) i j) y := by
    change ∃ y, S.rel 0 (X (f i) j) y
    rcases hu (f i) j with ⟨z,hz,e⟩|⟨l,e⟩
    · rw [e]
      exact ⟨_,number z (hz.trans (Last.power (by decide)))⟩
    · rw [e]
      exact ⟨_,hw l⟩
  choose Y hy using entry
  refine impossible_127 T Y (fit_127 T _ Y ht ?_)
  intro H _ g r hr
  exact (affine_iff S ((X ∘ f) ∘ g) (Y ∘ g) (fun i => hy (g i)) r
    (fun i => number (r i) (hr i)) os).mp

theorem move_entries_global {k : ℕ} [Fact p.Prime] {K : Type} [Field K] [Finite K]
    [Algebra (ZMod p) K] (hp : threshold (k+1) < p)
    {X : Fin m → Fin 5 → K} (hx : Readout p X)
    {u : Fin (k+1) → K} (hu : Entries X u) :
    ∃ Y : Fin m → Fin 5 → K, Global p Y := by
  have hi := entry_bound hp hx hu
  apply (global_max K).mpr
  by_cases lo : 2 ≤ m
  · obtain ⟨q,pr,_,hq,Y,hy,tr⟩ := auxiliary_prime hp lo hi hx hu 0
    letI := pr
    exact joint_bound (parts hp).1 hq hi hx hy tr
  exact le_trans (by omega : m ≤ 42) ((le_max_left _ _).trans (five_lower (parts hp).1))

theorem move_106 [Fact p.Prime] {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]
    (hp : threshold 106 < p) {X : Fin m → Fin 5 → K} (hx : Readout p X)
    {u : Fin 106 → K} (hu : Entries X u) :
    ∃ Y : Fin m → Fin 5 → K, Global p Y :=
  move_entries_global (k:=105) hp hx hu

theorem move_630 [Fact p.Prime] {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]
    (hp : threshold 630 < p) {X : Fin m → Fin 5 → K} (hx : Readout p X) :
    ∃ Y : Fin m → Fin 5 → K, Global p Y := by
  obtain ⟨u,hu⟩ := all_entries (r:=630) (m:=m)
    ((Nat.mul_le_mul_right 5 (local_bound hp hx)).trans (by decide)) X
  exact move_entries_global (k:=629) hp hx hu

theorem two_sided_106 (pr : p.Prime) (hp : threshold 106 < p) :
    weak p 5 = L 5 := by
  letI : Fact p.Prime := ⟨pr⟩
  apply exact_of_exclusion hp
  rintro m _ _ _ gap ⟨X,hx,_,u,hu⟩
  exact gap.not_ge ((global_max _).mp
    (move_106 hp hx hu))

theorem conjecture_1_6_five (pr : p.Prime) (hp : threshold 106 < p) :
    weak p 5 = Geometric.polytopeMax 5 := by
  rw [Geometric.polytopeMax_eq]
  exact two_sided_106 pr hp

theorem local_global_106 [Fact p.Prime] (hp : threshold 106 < p)
    (lo : 43 ≤ m) (hi : m ≤ 53) : LocalTest p m 106 ↔ GlobalTest p m 106 := by
  obtain ⟨localTest,globalTest⟩ := comparison hp lo hi
  rw [localTest,globalTest,two_sided_106 Fact.out hp]

assert_kernel_only joint_bound
assert_kernel_only entry_bound
assert_kernel_only move_entries_global
assert_kernel_only move_630
assert_kernel_only move_106
assert_kernel_only two_sided_106
assert_kernel_only conjecture_1_6_five
assert_kernel_only local_global_106
#print axioms Zakharov.Transport.move_630
#print axioms Zakharov.Transport.move_106
#print axioms Zakharov.Transport.two_sided_106
#print axioms Zakharov.Transport.conjecture_1_6_five
#print axioms Zakharov.Transport.local_global_106
end Zakharov.Transport
