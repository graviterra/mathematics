import TetraStereo.Combinatorics.ShortLastFourLower
import TetraStereo.Combinatorics.SmallPlanePrime

/-! # A numerical stabilization theorem through dimension four -/
namespace Zakharov.Last
open Short FiveThreshold Filter

variable {p n t : ℕ}

theorem four_upper [Fact p.Prime] (hp : 2^1048576 < p) : weak p 4 ≤ L 4 := by
  have lo := twenty
  by_contra! bad
  have hn : weak p 4 ≤ 126 := (field_caps Fact.out).2.trans (by decide)
  letI : Nontrivial (Fin (weak p 4)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨X,hX⟩ := weakAttained (Fact.out : p.Prime) 4
  obtain ⟨_,hle,_,h⟩ := prime_root (d:=3) (by decide) hn hp hX
  have ht := small_root_prime hp (three hp).le two.le (lo.trans bad.le) hX h.1 h.2.1 h.2.2
  exact bad.not_ge (to_lattice (d:=3) (by decide) hn hp hX (h.frameP (by decide) hp hle ht))

theorem four [Fact p.Prime] (hp : 2^1048576 < p) : weak p 4 = L 4 :=
  le_antisymm (four_upper hp) (four_lower hp)

theorem through_four (pr : p.Prime) (hp : 2^1048576 < p) (d : ℕ) (hd : d ≤ 4) :
    weak p d = L d := by
  letI : Fact p.Prime := ⟨pr⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact zero.trans L_zero.symm
  · exact one.trans L_one.symm
  · exact two.trans L_two.symm
  · exact (three hp).trans three_exact.symm
  · exact four hp

/-- Transfer a finite list of affine tests at a sufficiently large prime.
The size of this auxiliary prime does not enter the numerical cutoff. -/
theorem Root.specialize (M : ℕ) {X : Configuration (Fin n) 5}
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (h : Root (fun i j => (X i j : ℚ)) A)
    (hX : UnitConfig X) :
    ∃ q > M, ∃ pr : Fact q.Prime, letI := pr; ∃ Y : Fin n → Fin 5 → ZMod q,
      EmptySimplexPacking.Hollow q Y ∧ Root Y A := by
  obtain ⟨f,hf⟩ := family_of_integral hX
  have hh := eventually_all.mpr fun i => (f.affine _ _).mp (hf _ (h.2.2 i))
  have big : ∀ᶠ j in (Family.u : Filter ℕ), M + 1 ≤ j :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨j,hj,hj'⟩ := (big.and hh).exists
  refine ⟨f.p j,Nat.lt_of_succ_le (hj.trans (f.grows j)),⟨f.prime j⟩,f.X j,f.hollow j,h.1,h.2.1,fun i => ?_⟩
  obtain ⟨c,u,e⟩ := hj' i
  exact ⟨c,u,fun a => e a trivial⟩

assert_kernel_only four
assert_kernel_only through_four
assert_kernel_only Root.specialize
#print axioms Zakharov.Last.through_four
end Zakharov.Last
