import TetraStereo.Engine.RingRotorRefSquareJetCoeff
import Mathlib.Analysis.Normed.Operator.Asymptotics

/-!
# Cancellation of a discrepancy under two successive samples

The two maps interchange under a common linear approximation. A cubic
nonlinear remainder and a fifth-order discrepancy give agreement of the
two double steps through order six. The estimates use the ambient norm,
so they also apply to the maximum norm on a product phase space.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Asymptotics
open scoped Topology

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m k : ℕ} {u v : E → E}

/-- In a homogeneous term of positive degree, one slot pays the difference
between the inputs. Every other slot contributes a factor of the input size. -/
theorem jet_diagonal_difference (p : E [×(m + 1)]→L[ℝ] Y)
    (hu : u =O[𝓝 0] fun z => ‖z‖) (hv : v =O[𝓝 0] fun z => ‖z‖)
    (hd : (fun z => u z - v z) =O[𝓝 0] fun z => ‖z‖ ^ k) :
    (fun z => p (fun _ => u z) - p (fun _ => v z)) =O[𝓝 0] fun z => ‖z‖ ^ (m + k) := by
  have hm : (fun z => max ‖u z‖ ‖v z‖) =O[𝓝 0] fun z => ‖z‖ :=
    (hu.prod_left hv).norm_left
  have hb := ((hm.pow m).const_mul_left (‖p‖ * ((m + 1 : ℕ) : ℝ))).mul hd.norm_left
  simp only [← pow_add] at hb
  refine IsBigO.trans (IsBigO.of_norm_le ?_) hb
  intro z
  have he : (fun _ : Fin (m + 1) => u z) - (fun _ => v z) = fun _ => u z - v z := rfl
  simpa only [Fintype.card_fin, Nat.add_sub_cancel, he, pi_norm_const] using
    p.norm_image_sub_le (fun _ => u z) (fun _ => v z)

/-- Substituting two linearly bounded inputs into a map vanishing to order
`m + 1` raises the order of their difference by `m`. Truncating at the
target order avoids differentiating a big-O hypothesis. -/
theorem analytic_comp_sub_isBigO {f : E → Y} (ha : AnalyticAt ℝ f 0)
    (hf : f =O[𝓝 0] fun z => ‖z‖ ^ (m + 1))
    (hu : u =O[𝓝 0] fun z => ‖z‖) (hv : v =O[𝓝 0] fun z => ‖z‖)
    (hd : (fun z => u z - v z) =O[𝓝 0] fun z => ‖z‖ ^ k) :
    (fun z => f (u z) - f (v z)) =O[𝓝 0] fun z => ‖z‖ ^ (m + k) := by
  obtain ⟨p, hp⟩ := ha
  have ht := hp.isBigO_sub_partialSum_pow (m + k)
  simp only [zero_add] at ht
  have hr (w : E → E) (hw : w =O[𝓝 0] fun z => ‖z‖) :
      (fun z => f (w z) - p.partialSum (m + k) (w z)) =O[𝓝 0] fun z => ‖z‖ ^ (m + k) :=
    (ht.comp_tendsto (hw.trans_tendsto tendsto_norm_zero)).trans (hw.norm_left.pow _)
  have hs : (fun z => p.partialSum (m + k) (u z) - p.partialSum (m + k) (v z))
      =O[𝓝 0] fun z => ‖z‖ ^ (m + k) := by
    simp only [FormalMultilinearSeries.partialSum, ← Finset.sum_sub_distrib]
    refine IsBigO.sum (A := fun i z => p i (fun _ => u z) - p i (fun _ => v z)) ?_
    intro i _
    by_cases hi : i < m + 1
    · simp only [jet_diagonal_zero hp hf i hi, sub_self]
      exact isBigO_zero _ _
    · cases i with
      | zero => exact (hi (Nat.succ_pos _)).elim
      | succ i =>
        exact (jet_diagonal_difference (p (i + 1)) hu hv hd).trans
          (jet_norm_pow_mono (Nat.add_le_add_right (Nat.le_of_succ_le_succ (le_of_not_gt hi)) k))
  refine (((hr u hu).sub (hr v hv)).add hs).congr_left ?_
  intro z
  abel

variable {P Q : E → E} {S : E →L[ℝ] E}

/-- Exact cancellation of the linear contribution to the second step.
The remainder contributes `m` powers and the discrepancy contributes `k + 1`. -/
theorem square_discrepancy_isBigO (hP : AnalyticAt ℝ P 0) (hQ : AnalyticAt ℝ Q 0)
    (hPS : ∀ z, P (S z) = S (Q z)) (hQS : ∀ z, Q (S z) = S (P z))
    (hp : (fun z => P z - S z) =O[𝓝 0] fun z => ‖z‖ ^ (m + 1))
    (hq : (fun z => Q z - S z) =O[𝓝 0] fun z => ‖z‖ ^ (m + 1))
    (hd : (fun z => P z - Q z) =O[𝓝 0] fun z => ‖z‖ ^ (k + 1)) :
    (fun z => P (P z) - Q (Q z)) =O[𝓝 0] fun z => ‖z‖ ^ (m + k + 1) := by
  have hs : S =O[𝓝 0] fun z => ‖z‖ := (S.isBigO_id _).norm_right
  have hm : (fun z : E => ‖z‖ ^ (m + 1)) =O[𝓝 0] fun z => ‖z‖ := by
    simpa only [pow_one] using (jet_norm_pow_mono (E := E) (Nat.succ_le_succ (Nat.zero_le m)))
  have hu : P =O[𝓝 0] fun z => ‖z‖ :=
    ((hp.trans hm).add hs).congr_left fun z => sub_add_cancel _ _
  have hv : Q =O[𝓝 0] fun z => ‖z‖ :=
    ((hq.trans hm).add hs).congr_left fun z => sub_add_cancel _ _
  have hr := analytic_comp_sub_isBigO (hP.sub (S.analyticAt _)) hp hu hv hd
  have he := analytic_comp_sub_isBigO (hP.sub hQ) hd hv hs hq
  rw [← Nat.add_assoc] at hr
  rw [← Nat.add_assoc, Nat.add_comm k m] at he
  refine (hr.add he).congr_left ?_
  intro z
  simp only [Pi.sub_apply, hPS, hQS]
  abel

/-- A cubic remainder and a fifth-order discrepancy leave all mixed
derivatives of the double samples equal through degree six. -/
theorem square_jet_six (hP : AnalyticOnNhd ℝ P univ) (hQ : AnalyticOnNhd ℝ Q univ)
    (hPS : ∀ z, P (S z) = S (Q z)) (hQS : ∀ z, Q (S z) = S (P z))
    (hp : (fun z => P z - S z) =O[𝓝 0] fun z => ‖z‖ ^ 3)
    (hq : (fun z => Q z - S z) =O[𝓝 0] fun z => ‖z‖ ^ 3)
    (hd : (fun z => P z - Q z) =O[𝓝 0] fun z => ‖z‖ ^ 5) :
    ∀ i ≤ 6, iteratedFDeriv ℝ i (P ∘ P) 0 = iteratedFDeriv ℝ i (Q ∘ Q) 0 := by
  have hb := square_discrepancy_isBigO (m := 2) (k := 4) (hP 0 (mem_univ _))
    (hQ 0 (mem_univ _)) hPS hQS hp hq hd
  intro i hi
  exact analytic_jet_eq_of_isBigO (hP.comp hP (mapsTo_univ _ _)) (hQ.comp hQ (mapsTo_univ _ _))
    hb i (Nat.lt_succ_of_le hi)

assert_kernel_only jet_diagonal_difference
assert_kernel_only analytic_comp_sub_isBigO
assert_kernel_only square_discrepancy_isBigO
assert_kernel_only square_jet_six

end TetraStereo.Engine.RingSaddle.Passage
end
