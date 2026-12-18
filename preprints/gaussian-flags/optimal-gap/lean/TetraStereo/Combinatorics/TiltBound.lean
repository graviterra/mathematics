import TetraStereo.Combinatorics.ExactFrames
import TetraStereo.Combinatorics.TiltVariation
import TetraStereo.Combinatorics.Minor

/-! A common lower bound on the tilted potential. All bases used to
prove boundedness are fixed before the metric varies. -/
namespace Graviterra.TiltBound
open Module Spectator SignedFrames SignedRank CommonMetric TiltVariation RationalFlags
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)
variable {a : Basis (Fin n) ℝ V} {p q r : Flag V} {z y : Fin n → ℝ}

def correction (d : Shows a p z) :=
  p.offset * Real.log (b.toBasis.toMatrix a).det + ∑ j, p.w j * Minor.loss a (d.cut j)

theorem weighted (d : Shows a p z) (x : MomentBalance.graph n) (h : Fin n → ℝ)
    (full : (∑ i, h i) = Real.log (first x).det + Real.log (b.toBasis.toMatrix a).det)
    (small : ∀ s : Finset (Fin n), (∑ i ∈ s, h i) ≤ VolumeBound.logVol (first x *
      Resolution.basisCols b (Submodule.span ℝ (a '' (s : Set (Fin n))))) + Minor.loss a s) :
    ∑ i, z i * h i ≤ φ b p (first x) + correction b d := by
  have hcut (j) : (∑ i ∈ d.cut j, h i) ≤
      GramVariation.logVol (first x * Resolution.basisCols b (p.U j)) + Minor.loss a (d.cut j) := by
    rw [d.spans]
    exact small _
  have e : ∑ i, z i * h i =
      p.offset * ∑ i, h i + ∑ j, p.w j * ∑ i ∈ d.cut j, h i := by
    simp_rw [d.score, add_mul, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]
    rw [Finset.sum_comm (f := fun i j => p.w j * ((if i ∈ d.cut j then 1 else 0) * h i))]
    simp [Finset.mul_sum]
  rw [e,full,φ,fullVol _ (invertible x),correction]
  have g := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hcut j) (p.hw j))
  simp only [mul_add,Finset.sum_add_distrib] at g ⊢
  linarith

def Bounded (f : Ambient n → ℝ) : Prop :=
  ∃ C, ∀ x : MomentBalance.graph n, C ≤ f (first x)

theorem opposite (d : Shows a p z) (e : Shows a q (fun i => -z i)) :
    Bounded (fun g => φ b p g + φ b q g) := by
  refine ⟨-correction b d - correction b e,fun x => ?_⟩
  obtain ⟨h,h₁,h₂⟩ := Minor.weights b a x
  have l := weighted b d x h h₁ h₂
  have m := weighted b e x h h₁ h₂
  simp only [neg_mul,Finset.sum_neg_distrib] at m
  linarith

theorem three (d : Shows a p (fun i => z i + y i))
    (e : Shows a q (fun i => -z i)) (f : Shows a r (fun i => -y i)) :
    Bounded (fun g => φ b p g + φ b q g + φ b r g) := by
  refine ⟨-correction b d - correction b e - correction b f,fun x => ?_⟩
  obtain ⟨h,h₁,h₂⟩ := Minor.weights b a x
  have l := weighted b d x h h₁ h₂
  have m := weighted b e x h h₁ h₂
  have k := weighted b f x h h₁ h₂
  simp only [add_mul,Finset.sum_add_distrib,neg_mul,Finset.sum_neg_distrib] at l m k
  linarith

theorem sumFloor {ι : Type*} [Fintype ι] {f : ι → Ambient n → ℝ} (h : ∀ i, Bounded (f i)) :
    Bounded (fun g => ∑ i, f i g) := by
  unfold Bounded at *
  choose C hc using h
  exact ⟨∑ i, C i,fun x => Finset.sum_le_sum fun i _ => hc i x⟩


theorem cyclic (f : Fin 7 → ℝ) (j : Fin 7) : (∑ i, f (i+j)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight j) f

theorem aggregate (P N : Family V) (W : Totals V)
    (pair : ∀ i, Bounded (fun g => φ b (P (i+2)) g + φ b (N i) g))
    (triple : ∀ j i, Bounded (fun g =>
      φ b (W i j) g + φ b (N (left i j)) g + φ b (N (right i j)) g)) :
    Bounded (total b P N W) := by
  obtain ⟨A,hA⟩ := sumFloor pair
  obtain ⟨C,hC⟩ := sumFloor (fun j => sumFloor (triple j))
  refine ⟨((761/72-2)*A+C/3)/7, fun x => ?_⟩
  have a := hA x
  have c := hC x
  let f := fun i => φ b (N i) (first x)
  have ea := cyclic (fun i => φ b (P i) (first x)) 2
  have el (j) : (∑ i, φ b (N (left i j)) (first x)) = ∑ i, f i :=
    cyclic f (![2,6,1] j)
  have er (j) : (∑ i, φ b (N (right i j)) (first x)) = ∑ i, f i :=
    cyclic f (![1,2,6] j)
  dsimp only at a c
  rw [Finset.sum_add_distrib,ea] at a
  simp only [Finset.sum_add_distrib,el,er,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at c
  unfold f at c
  unfold TiltVariation.total
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm (f := fun j i => φ b (W i j) (first x))] at c
  norm_num at c
  linarith

theorem applyGap [NeZero n] (d : Diagram V)
    (lb : Bounded (total b d.P d.N d.W)) : 113107/5000000 < averageCost d.W := by
  have h i j := calculations (d.frame i 0 j)
  refine TiltVariation.rawGap b d.P d.N d.W lb (fun i => (h i 2).1)
    (fun i => (h i 0).2.1) (fun i j => (h i j).2.2.1) ?_ ?_
  · intro i
    exact ⟨(h i 2).2.2.2.1.ge,(h i 0).2.2.2.1.ge,(h i 1).2.2.2.1.ge⟩
  · intro i
    exact ⟨(h i 0).2.2.2.2.1.ge,(h i 0).2.2.2.2.2.ge,
      (h i 1).2.2.2.2.1.ge,(h i 1).2.2.2.2.2.ge,
      (h i 2).2.2.2.2.1.ge,(h i 2).2.2.2.2.2.ge⟩

variable {U : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] [Nontrivial U]

/-- A strict lower bound on the average of the 84 positive elementary
comparisons. The rational inputs supply no auxiliary metric. -/
theorem uniform (d : Model U) (slots : DualSlots d) : 113107/5000000 < meanQ d := by
  letI : NeZero (finrank ℚ U) := ⟨(finrank_pos (R := ℚ) (M := U)).ne'⟩
  let B := EuclideanSpace.basisFun (Fin (finrank ℚ U)) ℝ
  rw [mean_eq change d]
  apply applyGap B
  apply aggregate
  · intro i
    exact opposite B (transport change (d.frame i 0 0).hs) (transport change (d.frame i 0 0).hu)
  intro j i
  exact three B (transport change (d.frame i 0 j).hw)
    (transport change (slots.first i j)) (transport change (slots.second i j))

theorem defect (d : Model U) (slots : DualSlots d) (D : ℝ)
    (bound : ∀ i r j k, costQ (d.T i r j) (d.T i r k) ≤ D) : 113107/5000000 < D :=
  (uniform d slots).trans_le (mean_le d D bound)

#print axioms weighted
#print axioms three
#print axioms aggregate
#print axioms uniform
#print axioms defect
end
end Graviterra.TiltBound
