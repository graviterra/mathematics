import TetraStereo.Combinatorics.UniversalMolJointRenameSamplesPanel
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform stability of the minimum panel in feature coordinates

For any fixed panel of distinct bases, take the largest operator norm
of a linear interpolation inverse over all subsets of panel positions.
The resulting constant is finite and may be large. It is independent
of both poses. The metric here compares all squared separations and
signed volumes, without a claim about coordinate or experimental error.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep
open HexagonStrip Polynomial
noncomputable section

variable {m n : ℕ} (base : Fin m → ℝ)

def project (n : ℕ) (s : Finset (Fin m)) : (Feature n → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun v i := read (base i) v (labels n)
  map_add' v w := by
    funext i
    change read (base i) (v + w) (labels n) = read (base i) v (labels n) + read (base i) w (labels n)
    induction labels n with
    | nil => simp [read]
    | cons a js ih => simp only [read,Pi.add_apply,ih]; ring
  map_smul' r v := by
    funext i
    change read (base i) (r • v) (labels n) = r * read (base i) v (labels n)
    induction labels n with
    | nil => simp [read]
    | cons a js ih => simp only [read,Pi.smul_apply,smul_eq_mul,ih]; ring

theorem injective_project (inj : Function.Injective base) (s : Finset (Fin m))
    (large : (labels n).length - 1 < s.card) : Function.Injective (project base n s) := by
  intro v w e
  by_cases h : word v (labels n) = word w (labels n)
  · exact funext fun j => word_injective _ h j (labels_full n j)
  let d := word v (labels n) - word w (labels n)
  have sub : s.image base ⊆ d.roots.toFinset := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (sub_ne_zero.mpr h)).mpr
    rw [IsRoot.def,eval_sub,word_eval,word_eval,sub_eq_zero]
    exact congrFun e ⟨i,hi⟩
  have le := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le (word_degree _ _) (word_degree _ _)))))
  rw [Finset.card_image_of_injective _ inj] at le
  exact (large.not_ge le).elim

def gain (n : ℕ) := Finset.univ.sup' Finset.univ_nonempty
  (fun s => ‖(project base n s).leftInverse.toContinuousLinearMap‖)

theorem interpolate (inj : Function.Injective base) (s : Finset (Fin m))
    (large : (labels n).length - 1 < s.card) (v w : Feature n → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (small : ∀ i ∈ s, |read (base i) v (labels n) - read (base i) w (labels n)| ≤ r) :
    ‖v-w‖ ≤ gain base n * r := by
  let f := project base n s
  have h : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr (injective_project base inj s large)
  have le : ‖f (v-w)‖ ≤ r := by
    rw [map_sub,pi_norm_le_iff_of_nonneg hr]
    intro i
    rw [Real.norm_eq_abs]
    exact small _ i.property
  calc
    ‖v-w‖ = ‖f.leftInverse.toContinuousLinearMap (f (v-w))‖ :=
      congrArg norm (LinearMap.leftInverse_apply_of_inj h (v-w)).symm
    _ ≤ _ := (f.leftInverse.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul (Finset.le_sup' (fun s => ‖(project base n s).leftInverse.toContinuousLinearMap‖)
        (Finset.mem_univ s)) le (norm_nonneg _) ((norm_nonneg _).trans
          (Finset.le_sup' (fun s => ‖(project base n s).leftInverse.toContinuousLinearMap‖)
            (Finset.mem_univ s))))

end
assert_kernel_only injective_project
assert_kernel_only interpolate
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep
