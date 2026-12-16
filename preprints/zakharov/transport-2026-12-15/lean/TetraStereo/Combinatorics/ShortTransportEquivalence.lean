import TetraStereo.Combinatorics.ShortTransportAssemble
import TetraStereo.Combinatorics.ShortTransportFull
import TetraStereo.Combinatorics.ShortTransportQuotient
import TetraStereo.Combinatorics.ShortTransportBase

/-!
# A criterion using only mixed lists, affine functions and finite sums

On a support, collect all the prime-valued affine readings of the points
on that support. Their joint values forbid a full-support zero sum.
This is enough for the quantitative separation step on that support,
even if smaller supports have to use different readings.
-/
namespace Zakharov.Transport
open Short
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    {ι : Type} {X : ι → Fin 5 → K}

theorem Readout.restrict (h : Readout p X) {J : Type} (e : J ↪ ι) :
    Readout p (X ∘ e) := by
  rintro f ⟨i,j,hij⟩
  exact h (e ∘ f) ⟨i,j,fun he => hij (e.injective he)⟩

variable [Fintype ι] [Nontrivial ι]

theorem Readout.step_at {n : ℕ} (h : Readout p X) (hn : Fintype.card ι ≤ n) :
    improves n (affine X) := by
  obtain ⟨d,Y,hy,ha⟩ := quotient X h
  intro t A rows stop
  obtain ⟨w,hm,pos,hw⟩ := uniform rows stop
  obtain ⟨r,hr,hf,ne⟩ := full_row hy hn (cost_pos (Fintype.card_pos.trans_le hn) t) pos hm
  refine ⟨r,fun j => ?_,ha r hf,fun hin => ne (hw r hin)⟩
  have hj := hr j
  rw [Int.abs_eq_natAbs] at hj
  exact Int.ofNat_le.mp hj

theorem Readout.step (h : Readout p X) (hn : Fintype.card ι ≤ 126) :
    improves 126 (affine X) := h.step_at hn

theorem tree_of_readout_cost {n : ℕ} (hp : cost n 6 < p) (hn : Fintype.card ι ≤ n)
    (h : Readout p X) : ∃ T : Tree n 5 ι, T.fits X := by
  letI : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  refine assemble_of_cost (Fintype.card_pos.trans_le hn) hp X h.injective ?_
  intro J _ _ e
  exact (h.restrict e).step_at ((Fintype.card_le_of_injective e e.injective).trans hn)

theorem readout_iff_cost {n : ℕ} (hp : cost n 6 < p) (hn : Fintype.card ι ≤ n) :
    Readout p X ↔ ∃ T : Tree n 5 ι, T.fits X := by
  have pos := Fintype.card_pos.trans_le hn
  exact ⟨tree_of_readout_cost hp hn,fun ⟨T,ht⟩ =>
    readout_of_cost T ht pos ((cost_mono pos (show 5 ≤ 6 by decide)).trans_lt hp)⟩

theorem tree_of_readout (hp : 2^1048576 < p) (hn : Fintype.card ι ≤ 126)
    (h : Readout p X) : ∃ T : Tree 126 5 ι, T.fits X :=
  tree_of_readout_cost (Last.cost_lt (d:=4) le_rfl hp) hn h

theorem readout_iff (hp : 2^1048576 < p) (hn : Fintype.card ι ≤ 126) :
    Readout p X ↔ ∃ T : Tree 126 5 ι, T.fits X :=
  readout_iff_cost (Last.cost_lt (d:=4) le_rfl hp) hn

theorem cost_127 : cost 127 6 < 2^12091 := by decide +kernel

theorem tree_127 {X : Fin 127 → Fin 5 → K} (hp : 2^1048576 < p)
    (h : Readout p X) : ∃ T : Tree 127 5 (Fin 127), T.fits X :=
  tree_of_readout_cost (cost_127.trans ((Last.power (by decide : 12091 ≤ 1048576)).trans_lt hp))
    (by simp) h

assert_kernel_only Readout.restrict
assert_kernel_only Readout.step_at
assert_kernel_only Readout.step
assert_kernel_only tree_of_readout_cost
assert_kernel_only readout_iff_cost
assert_kernel_only tree_of_readout
assert_kernel_only readout_iff
assert_kernel_only cost_127
assert_kernel_only tree_127
#print axioms Zakharov.Transport.readout_iff
#print axioms Zakharov.Transport.tree_127
end Zakharov.Transport
