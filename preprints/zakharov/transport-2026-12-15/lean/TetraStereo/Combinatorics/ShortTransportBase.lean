import TetraStereo.Combinatorics.ShortTransportReadout

/-!
# Readouts exclude mixed zero sums and collisions

An affine expression on a zero-sum list of length p has sum zero
in characteristic p. Over the prime field, a single coordinate with
nonzero sum supplies the converse.
-/
namespace Zakharov.Transport
open EmptySimplexPacking Finset

variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
  {X : ι → Fin 5 → K}

private theorem prime_zero (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    (p : K) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) K),ZMod.natCast_self,map_zero]

theorem Readout.constant (h : Readout p X) (f : Fin p → ι) (hz : ∑ i, X (f i) = 0)
    (i j : Fin p) : f i = f j := by
  by_contra ne
  obtain ⟨r,⟨c,u,hr⟩,bad⟩ := h f ⟨i,j,ne⟩
  apply bad
  apply (algebraMap (ZMod p) K).injective
  have zero (l) : ∑ i, X (f i) l = 0 := by simpa [sum_apply] using congrFun hz l
  rw [map_sum,map_zero]
  simp only [hr,sum_add_distrib]
  rw [sum_comm (f := fun i l => u l * X (f i) l)]
  simp [← mul_sum,zero,nsmul_eq_mul,prime_zero K p]

theorem Readout.injective (h : Readout p X) : Function.Injective X := by
  intro a b he
  let i : Fin p := ⟨0,(Fact.out : p.Prime).pos⟩
  let j : Fin p := ⟨1,(Fact.out : p.Prime).one_lt⟩
  have ne : j ≠ i := by simp [i,j]
  let f : Fin p → ι := fun l => if l = i then a else b
  have eq (l) : X (f l) = X b := by simp [f,apply_ite X,he]
  have hz : ∑ l, X (f l) = 0 := by
    funext k
    simp [sum_apply,eq,nsmul_eq_mul,prime_zero K p]
  simpa [f,ne] using h.constant f hz i j

theorem readout_iff_hollow {Y : ι → Fin 5 → ZMod p} : Readout p Y ↔ Hollow p Y := by
  refine ⟨fun h => h.constant,?_⟩
  intro h f mixed
  have ne : ∑ i, Y (f i) ≠ 0 := by
    obtain ⟨i,j,hij⟩ := mixed
    exact fun hz => hij (h f hz i j)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  refine ⟨fun i => Y (f i) j,⟨0,fun l => if l = j then 1 else 0,fun i => ?_⟩,
    by simpa [sum_apply] using hj⟩
  simp

assert_kernel_only Readout.constant
assert_kernel_only Readout.injective
assert_kernel_only readout_iff_hollow
#print axioms Zakharov.Transport.readout_iff_hollow
end Zakharov.Transport
