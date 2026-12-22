import TetraStereo.Gaussian.Fragment
import TetraStereo.Gaussian.Median
import TetraStereo.Gaussian.Quantile

/-!
# Two bits and their parity

At the first block the alphabet is Fin 2. Any two of the three reports give
coordinates on the four outcomes. Each median is compared with the same two
cuts of the full report, using only the nested pair laws.
-/

noncomputable section
open MeasureTheory Set
namespace Gaussian.Fragment
open Tail

/-- First bit, second bit, and their sum modulo two. -/
def coin (i : Fin 3) : Read 0 := fun z =>
  if i = 0 then z.1 else if i = 1 then z.2 else z.1 + z.2

theorem coin_pair {i j : Fin 3} (h : i ≠ j) :
    Function.Bijective (fun z => (coin i z, coin j z)) := by
  have all : ∀ i j : Fin 3, i ≠ j →
      (∀ a b, (coin i a, coin j a) = (coin i b, coin j b) → a = b) ∧
      (∀ b, ∃ a, (coin i a, coin j a) = b) := by decide
  exact all i j h

variable {L : Type*} [Lattice L] [OrderBot L] (D : Fragment L)

def coinCut (i : Fin 3) := D.axis 0 (coin i) 0

theorem coinLaw (i : Fin 3) : Nested D.bell D.d (D.axis 0 (coin i)) (D.full 0) := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact D.axisLaw (f := coin i) (g := coin j) (coin_pair hj.symm)

/-- The atomless product splits equally along the diagonal. -/
theorem coin_half (i : Fin 3) : D.d (D.coinCut i) = 1/2 := by
  rw [coinCut, (D.coinLaw i).fst]
  simpa only [X, sub_nonneg, mem_prod, mem_univ, true_and, probReal_univ, one_pow] using
    (Quantile.triangles D.bell.μ MeasurableSet.univ).1

theorem coin_quarter {i j : Fin 3} (h : i ≠ j) :
    D.d (D.coinCut i ⊓ D.coinCut j) = 1/4 := by
  have half := D.coin_half i
  rw [coinCut, (D.coinLaw i).unit] at half
  rw [coinCut, coinCut, D.pair_axis (f := coin i) (g := coin j) (coin_pair h), half]
  norm_num

/-- The exact two errors for each report at the common tercile cuts. -/
theorem coin_errors {h k : ℝ} (hh : common h = 2/3) (hk : common k = 1/3) (i : Fin 3) :
    D.d (D.coinCut i) - D.d (D.coinCut i ⊓ D.full 0 h) = 1/18 ∧
    D.d (D.full 0 k) - D.d (D.full 0 k ⊓ D.coinCut i) = 1/18 := by
  have g := D.coinLaw i
  obtain ⟨hi, lo⟩ := Quantile.median D.bell.μ D.bell.right hh hk
  unfold coinCut
  rw [g.outside, inf_comm (D.full 0 k), g.joint, g.full]
  refine ⟨hi, ?_⟩
  have hx : MeasurableSet (X 0) :=
    measurableSet_le measurable_const (measurable_fst.sub measurable_snd)
  have hm : (D.bell.μ.prod D.bell.μ).real (M k) = common k := by
    rw [show M k = Ici k ×ˢ univ by ext z; simp [M], measureReal_prod_prod,
      probReal_univ, mul_one, D.bell.right]
  have hd : M k \ X 0 = {z : ℝ × ℝ | k ≤ z.1 ∧ z.1 - z.2 < 0} := by
    ext z; simp [M, X]
  have t := measureReal_diff_add_inter (μ := D.bell.μ.prod D.bell.μ) (s := M k) hx
  rw [hd, lo, hm, inter_comm] at t
  linarith only [t]

/-- The fragment alone forces a positive distributivity defect on the concrete
three median cuts. The two witness thresholds are constructed internally. -/
theorem coin_obstruction :
    let U := D.coinCut 0
    let V := D.coinCut 1
    let W := D.coinCut 2
    D.d (U ⊔ V ⊔ W) ≤ 5/6 ∧ 1/6 ≤ D.d (U ⊓ V ⊓ W) ∧
    1/12 ≤ D.d (W ⊓ (U ⊔ V)) - D.d ((W ⊓ U) ⊔ (W ⊓ V)) := by
  obtain ⟨h, h₀⟩ := Quantile.exists_cut D.bell.μ (p := 2/3) (by norm_num) (by norm_num)
  obtain ⟨k, k₀⟩ := Quantile.exists_cut D.bell.μ (p := 1/3) (by norm_num) (by norm_num)
  rw [D.bell.right] at h₀ k₀
  have err := D.coin_errors h₀ k₀
  exact Median.obstruction D.mono D.modular (D.coin_half 0) (D.coin_half 1) (D.coin_half 2)
    (D.coin_quarter (by decide)) (D.coin_quarter (by decide)) (D.coin_quarter (by decide))
    (((D.o2 0).full h).trans h₀) (((D.o2 0).full k).trans k₀)
    (err 0).1.le (err 1).1.le (err 2).1.le (err 0).2.le (err 1).2.le (err 2).2.le

#print axioms coin_pair
#print axioms coin_half
#print axioms coin_quarter
#print axioms coin_errors
#print axioms coin_obstruction
end Gaussian.Fragment
