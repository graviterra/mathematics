import TetraStereo.Combinatorics.TiltGap
import TetraStereo.Combinatorics.Resolution

/-! The tilted potential uses the 21 pair totals in addition to the
14 singletons. A lower bound on this single scalar function suffices. -/
namespace Graviterra.TiltVariation
open Matrix SignedRank Resolution CommonMetric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)

def φ (p : Flag V) (g : Ambient n) : ℝ :=
  p.offset * GramVariation.logVol g +
  ∑ i, p.w i * GramVariation.logVol (g * basisCols b (p.U i))

def total (P N : Family V) (W : Totals V) (g : Ambient n) : ℝ :=
  (∑ i, ((761/72-2)*φ b (P i) g + (761/72)*φ b (N i) g +
    (∑ j, φ b (W i j) g)/3))/7

theorem fullVol (g : Ambient n) (h : g.det ≠ 0) :
    GramVariation.logVol g = Real.log g.det := by
  unfold GramVariation.logVol
  rw [det_mul,det_transpose,Real.log_mul h h]
  ring

theorem contFlag (p : Flag V) :
    Continuous (fun x : MomentBalance.graph n => φ b p (first x)) := by
  unfold φ
  apply Continuous.add
  · simp only [fun x => fullVol (first x) (invertible x)]
    exact continuous_const.mul (continuous_first.matrix_det.log invertible)
  apply continuous_finset_sum
  intro i _
  apply Continuous.mul continuous_const
  exact contVol first continuous_first (basisCols b (p.U i))
    (fun x => (qr b (p.U i) (stdOrthonormalBasis ℝ _) x).choose)

theorem contTotal (P N : Family V) (W : Totals V) :
    Continuous (fun x : MomentBalance.graph n => total b P N W (first x)) := by
  unfold total
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  apply Continuous.add
  · exact (continuous_const.mul (contFlag b _)).add (continuous_const.mul (contFlag b _))
  apply Continuous.div_const
  exact continuous_finset_sum _ fun j _ => contFlag b (W i j)

def moved (x : MomentBalance.graph n) (p : Flag V) := mat b (acted (move b x) p)

theorem symmMoved (x : MomentBalance.graph n) (p : Flag V) :
    (moved b x p)ᵀ = moved b x p :=
  TraceCut.symmetric _ _ _ (fun _ => TraceCut.proj_laws b _)

theorem diffFlag (p : Flag V) (x : MomentBalance.graph n)
    (H : Ambient n) (symm : Hᵀ = H) :
    HasDerivAt (fun t : ℝ => φ b p ((1+t • H)*first x))
      (trace (H * moved b x p)) 0 := by
  have full := GramVariation.factor (1 : Ambient n) (first x) H
    (by simp) (invertible x) symm
  simp only [Matrix.one_mul,transpose_one,Matrix.mul_one] at full
  have term (i : Fin p.levels) :
      HasDerivAt (fun t : ℝ => p.w i * GramVariation.logVol
        (((1+t • H)*first x) * basisCols b (p.U i)))
        (p.w i * trace (H * TraceCut.proj b (push (move b x) (p.U i)))) 0 := by
    obtain ⟨d,hd⟩ := qr b (p.U i) (stdOrthonormalBasis ℝ _) x
    rw [← hd]
    exact (diffVol _ _ _ d symm).const_mul _
  simp only [moved,mat,acted,TraceCut.representative,TraceCut.spectral,TraceCut.jumps,
    Matrix.mul_add,Matrix.mul_sum,Matrix.mul_smul,Matrix.mul_one,trace_smul,trace_add,
    trace_sum,smul_eq_mul]
  exact (full.const_mul p.offset).add (HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i t => p.w i * GramVariation.logVol
      (((1+t • H)*first x) * basisCols b (p.U i)))
    (fun i _ => term i))

def combined (P N : Family V) (W : Totals V) (x : MomentBalance.graph n) : Ambient n :=
  (1/7 : ℝ) • ∑ i, ((761/72-2 : ℝ) • moved b x (P i) + (761/72 : ℝ) • moved b x (N i) +
    (1/3 : ℝ) • ∑ j, moved b x (W i j))

theorem combine (P N : Family V) (W : Totals V) (x : MomentBalance.graph n) :
    combined b P N W x = Matrix.of (TiltGap.residual
      (rows b (fun i => acted (move b x) (P i)))
      (rows b (fun i => acted (move b x) (N i)))
      (values b (fun i j => acted (move b x) (W i j)))) := by
  ext i j
  simp only [combined,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sum_apply,
    Matrix.of_apply,TiltGap.residual,TiltGap.drift,FanoGap.mean,TiltGap.middle,
    FanoGap.Three,Function.comp_apply,Fin.sum_univ_three,rows,values,entry,moved,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
  ring

theorem diffTotal (P N : Family V) (W : Totals V) (x : MomentBalance.graph n) :
    let H := combined b P N W x
    HasDerivAt (fun t : ℝ => total b P N W ((1+t • H)*first x))
      (∑ i, ∑ j, (H i j)^2) 0 := by
  intro H
  have s : Hᵀ = H := by
    simp only [H,combined,transpose_sum,transpose_smul,transpose_add,symmMoved]
  have he : (∑ i, ((761/72-2)*trace (H * moved b x (P i)) +
      (761/72)*trace (H * moved b x (N i)) +
      (∑ j, trace (H * moved b x (W i j)))/3))/7 =
      ∑ i, ∑ j, (H i j)^2 := by
    calc
      _ = trace (H * combined b P N W x) := by
        simp only [combined,Matrix.mul_sum,trace_sum,Matrix.mul_smul,trace_smul,smul_eq_mul,
          Matrix.mul_add,trace_add,one_div,inv_mul_eq_div]
      _ = trace (H * Hᵀ) := by rw [s]
      _ = _ := by simp [trace,Matrix.mul_apply,sq]
  rw [← he]
  exact (HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i t => (761/72-2)*φ b (P i) ((1+t • H)*first x) +
      (761/72)*φ b (N i) ((1+t • H)*first x) +
      (∑ j, φ b (W i j) ((1+t • H)*first x))/3)
    (fun i _ => (((diffFlag b (P i) x H s).const_mul _).add
      ((diffFlag b (N i) x H s).const_mul _)).add
      ((HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun j t => φ b (W i j) ((1+t • H)*first x))
        (fun j _ => diffFlag b (W i j) x H s)).div_const 3))).div_const 7

/-- Once the total is bounded below, only the original flags and rank
information are needed. All metric variation is constructed internally. -/
theorem rawGap [NeZero n] (P N : Family V) (W : Totals V)
    (lb : ∃ C, ∀ x : MomentBalance.graph n, C ≤ total b P N W (first x))
    (pos : ∀ i, pair (P i) (P i) = 1) (neg : ∀ i, pair (N i) (N i) = 1)
    (totals : ∀ i j, pair (W i j) (W i j) = 2)
    (incident : ∀ i, 0 ≤ pair (P i) (N i) ∧
      0 ≤ pair (P (i+1)) (N i) ∧ 0 ≤ pair (P (i+3)) (N i))
    (inside : contained P W) :
    113107/5000000 < averageCost W := by
  apply TiltGap.matrixGap b
    (fun x i => acted (move b x) (P i)) (fun x i => acted (move b x) (N i))
    (fun x i j => acted (move b x) (W i j)) (total b P N W) (contTotal b P N W) lb
  · intro x
    have d := diffTotal b P N W x
    rw [combine] at d
    exact d
  · intro x i
    rw [invariant,pos]
  · intro x i
    rw [invariant,neg]
  · intro x i j
    rw [invariant,totals]
  · intro x i
    simpa only [invariant] using incident i
  · intro x i
    simpa only [invariant] using inside i
  · intro x
    simp only [averageCost,dist2,invariant,le_refl]

#print axioms contTotal
#print axioms diffTotal
#print axioms rawGap
end
end Graviterra.TiltVariation
