import TetraStereo.Combinatorics.LatticeFlat

/-! # Flat elimination including one or two labels

For two points, a single coordinate distinguishes the projections.
The constant and linear tests on the corresponding cubic relation
already force both coefficients to vanish.
-/

namespace Zakharov.Lattice
open EmptySimplex.Contraction EmptySimplexPacking Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]

theorem flat_elimination_small {v : ι → Space p 5} (hv : Hollow p v)
    {q : Space p 5} (fresh : ∀ i, v i ≠ q)
    (r : Fin 4 → Fin 5) (hr : Hollow p (fun i j => v i (r j)))
    {w : ι → ZMod p}
    (hk : ∀ j, Kills (fun i l => v i (r l)) (fun i => w i * (v i j - q j)) 4)
    (a : ι) : w a = 0 := by
  by_cases large : 2 < Fintype.card ι
  · exact flat_elimination hv fresh large r hr hk a
  obtain ⟨k,ne⟩ := Function.ne_iff.mp (fresh a)
  let u (i) := w i * (v i k - q k)
  have mass : ∑ i, u i = 0 := by simpa [u,mon] using hk k [] (by simp)
  suffices u a = 0 from (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr ne)
  by_cases other : ∃ b, b ≠ a
  · obtain ⟨b,hb⟩ := other
    have cover (i : ι) (hia : i ≠ a) : i = b := by
      by_contra hib
      apply large
      have h := card_le_univ ({i,b,a} : Finset ι)
      simpa [hia,hib,hb] using h
    have inj := hollow_injective (Fact.out : p.Prime).two_le (fun x : Space p 4 => by
      funext l; simp [nsmul_eq_mul]) hr
    obtain ⟨l,nl⟩ := Function.ne_iff.mp (inj.ne hb.symm)
    have test : ∑ i, u i * v i (r l) = 0 := by simpa [u,mon] using hk k [l] (by simp)
    have sub : ∑ i, u i * (v i (r l) - v b (r l)) = 0 := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,test,mass,zero_mul,sub_zero]
    rw [sum_eq_single a (fun i _ hia => by simp [cover i hia]) (by simp)] at sub
    exact (mul_eq_zero.mp sub).resolve_right (sub_ne_zero.mpr nl)
  · rwa [sum_eq_single a (fun i _ hi => (other ⟨i,hi⟩).elim) (by simp)] at mass

assert_kernel_only flat_elimination_small
#print axioms Zakharov.Lattice.flat_elimination_small
end Zakharov.Lattice
