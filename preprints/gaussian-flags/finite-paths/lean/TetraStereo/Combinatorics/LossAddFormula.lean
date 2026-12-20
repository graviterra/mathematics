import TetraStereo.Combinatorics.LossAddAffine

/-! # Finite nonnegative combinations on one common chain are path readings

Evaluate a parenthesized expression directly on the pairwise losses of
the original alphabet. The result determines one uniform path, whose
value is the output of the metric calculation. No associativity of
addition in the ambient cone is assumed.
-/
namespace Graviterra.LossGrid
open Radix Fintype GridMetric SignedSelection ChainFactor
open scoped NNReal
noncomputable section
variable {A I : Type} [Fintype A] [Nonempty A]
  {S : Rules} (h : Output S) (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))

def scalar (x : I → ℝ) : Passage.Formula I → ℝ
  | .zero => 0
  | .read i => x i
  | .scaleBy a f => a * scalar x f
  | .add f g => scalar x f + scalar x g

theorem scalar_mono (F : Passage.Formula I) : Monotone fun x => scalar x F := by
  intro x y l
  induction F with
  | zero => exact le_rfl
  | read i => exact l i
  | scaleBy a _ v => exact mul_le_mul_of_nonneg_left v a.coe_nonneg
  | add _ _ v w => exact add_le_add v w

omit [Fintype A] [Nonempty A] in
private lemma model_chain {m : ℕ} {D : Fin m → Type} (e : A ≃ (∀ i, D i))
    {x y : Fin m → ℝ} (ax : Antitone x) (ay : Antitone y)
    (a b : ℝ) : model e x a ≤ model e y b ∨ model e y b ≤ model e x a := by
  by_cases t : ∀ i, b ≤ y i → a ≤ x i
  · left
    intro s r z
    exact (model_reads e y b s r).mpr fun i hi =>
      (model_reads e x a s r).mp z i (t i hi)
  push Not at t
  obtain ⟨j,hj,hx⟩ := t
  right
  intro s r z
  apply (model_reads e x a s r).mpr
  intro i hi
  have ij : i ≤ j := le_of_not_gt fun gt => hx.not_ge (hi.trans (ax gt.le))
  exact (model_reads e y b s r).mp z i (hj.trans (ay ij))

private theorem same_value {P Q : ℝ → Setoid A} (p : CubeAdapt.Path P)
    (q : CubeAdapt.Path Q) (eq : ∀ x y, x ≠ y → loss P x y = loss Q x y) :
    reading h c u p = reading h c u q := by
  have e := ext_loss p q eq
  subst Q
  rfl

variable [Nonempty I] (P : I → ℝ → Setoid A) (p : ∀ i, CubeAdapt.Path (P i))
  (chain : ∀ i j a b, P i a ≤ P j b ∨ P j b ≤ P i a)

include chain in
theorem formula_realization (F : Passage.Formula I) :
    ∃! R : ℝ → Setoid A, (∀ x y, x ≠ y →
        loss R x y = scalar (fun i => loss (P i) x y) F) ∧
      ∃ q : CubeAdapt.Path R, reading h c u q =
        F.run (G) (fun i => reading h c u (p i)) := by
  obtain ⟨m,d,e,t,_,r,_⟩ := common_family P p chain
  let s := fun (L : Passage.Formula I) (j : Fin m) => scalar (fun i => t i j) L
  let V := fun L => model e (s L)
  have anti (L) : Antitone (s L) :=
    fun _ _ le => scalar_mono L (fun i => (r i).1 le)
  have valid (L) : CubeAdapt.Path (V L) := (model_reads e _).path
  have losses (L) (x y : A) (ne : x ≠ y) :
      loss (V L) x y = scalar (fun i => loss (P i) x y) L := by
    obtain ⟨j,b,w⟩ := first_diff ne e
    unfold V
    rw [(model_reads e _).first_time (anti L) j b w]
    exact congrArg (fun z => scalar z L)
      (funext fun i => ((r i).2.2.first_time (r i).1 j b w).symm)
  refine ⟨V F,⟨losses F,valid F,?_⟩,fun _ a =>
    ext_loss a.2.choose (valid F) (fun x y ne => (a.1 x y ne).trans (losses F x y ne).symm)⟩
  induction F with
  | zero => exact loss_zero h c u (valid .zero) (losses .zero)
  | read i => exact same_value h c u (valid (.read i)) (p i) (losses (.read i))
  | scaleBy a L ih =>
    rw [Passage.Formula.run,← ih]
    apply loss_scale h c u (valid L) (valid (.scaleBy a L)) a
    intro x y ne
    rw [losses _ x y ne,losses _ x y ne,scalar]
  | add L M ih jh =>
    rw [Passage.Formula.run,← ih,← jh]
    refine addition h c u (valid L) (valid M) (model_chain e (anti L) (anti M))
      ⟨valid (.add L M),?_⟩
    intro x y ne
    rw [losses _ x y ne,losses _ x y ne,losses _ x y ne,scalar]

#print axioms scalar_mono
#print axioms formula_realization
end
end Graviterra.LossGrid
