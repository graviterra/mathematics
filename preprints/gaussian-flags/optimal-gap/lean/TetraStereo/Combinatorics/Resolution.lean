import TetraStereo.Combinatorics.FanoGap
import Mathlib.LinearAlgebra.Basis.Prod

/-! Build the complementary cut certificate from subspaces, once,
then derive the QR displays and the projection identity for every metric. -/
namespace Graviterra.Resolution
noncomputable section
open Matrix Module CommonMetric SignedRank
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n k : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)

theorem nonsingular {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℝ A] [Module ℝ B]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Basis ι ℝ A) (b' : Basis ι ℝ B)
    (e : A ≃ₗ[ℝ] B) : (LinearMap.toMatrix a b' e.toLinearMap).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse (B := LinearMap.toMatrix b' a e.symm.toLinearMap)
  rw [← LinearMap.toMatrix_comp]
  have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext; simp
  rw [h,LinearMap.toMatrix_id]

def move (x : MomentBalance.graph n) : V ≃ₗ[ℝ] V :=
  let A := first x
  let B := Matrix.of (MomentBalance.block x.val false)
  have h : A*B = 1 := by
    ext i j
    rw [one_apply]
    exact x.property i j
  Matrix.toLinOfInv b.toBasis b.toBasis h (_root_.mul_eq_one_comm.mp h)

omit [FiniteDimensional ℝ V] in
theorem move_matrix (x : MomentBalance.graph n) :
    LinearMap.toMatrix b.toBasis b.toBasis (move b x).toLinearMap = first x := by
  change LinearMap.toMatrix b.toBasis b.toBasis
    (Matrix.toLin b.toBasis b.toBasis (first x)) = first x
  rw [LinearMap.toMatrix_toLin]

def colsOf (U : Submodule ℝ V) (u : OrthonormalBasis (Fin k) ℝ U) :=
  LinearMap.toMatrix u.toBasis b.toBasis U.subtype

theorem trans (U : Submodule ℝ V) (u : OrthonormalBasis (Fin k) ℝ U) :
    (colsOf b U u)ᵀ = LinearMap.toMatrix b.toBasis u.toBasis
      (U.orthogonalProjection : V →ₗ[ℝ] U) := by
  ext i j
  simp only [colsOf,transpose_apply,LinearMap.toMatrix_apply,
    b.coe_toBasis_repr_apply,u.coe_toBasis_repr_apply,b.coe_toBasis,u.coe_toBasis,
    OrthonormalBasis.repr_apply_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
    Submodule.inner_orthogonalProjection_eq_of_mem_left]
  rw [real_inner_comm]

theorem orth (U : Submodule ℝ V) (u : OrthonormalBasis (Fin k) ℝ U) :
    (colsOf b U u)ᵀ * colsOf b U u = 1 := by
  rw [trans,colsOf,← LinearMap.toMatrix_comp]
  have h : (U.orthogonalProjection : V →ₗ[ℝ] U).comp U.subtype = LinearMap.id := by
    ext x
    simp
  rw [h,LinearMap.toMatrix_id]

theorem proj (U : Submodule ℝ V) (u : OrthonormalBasis (Fin k) ℝ U) :
    colsOf b U u * (colsOf b U u)ᵀ = TraceCut.proj b U := by
  rw [trans,colsOf,← LinearMap.toMatrix_comp]
  rfl

def push (e : V ≃ₗ[ℝ] V) (U : Submodule ℝ V) := U.map e.toLinearMap

theorem qr (U : Submodule ℝ V) (u : OrthonormalBasis (Fin k) ℝ U)
    (x : MomentBalance.graph n) :
    ∃ d : QR (first x * colsOf b U u), d.Q*d.Qᵀ = TraceCut.proj b (push (move b x) U) := by
  let e := move b x
  let W := push e U
  let f : U ≃ₗ[ℝ] W := e.submoduleMap U
  have eq : finrank ℝ W = k := by
    rw [← f.finrank_eq,finrank_eq_card_basis u.toBasis,Fintype.card_fin]
  let w := (stdOrthonormalBasis ℝ W).reindex (finCongr eq)
  have eq2 : first x * colsOf b U u =
      colsOf b W w * LinearMap.toMatrix u.toBasis w.toBasis f.toLinearMap := by
    rw [← move_matrix b x,colsOf,colsOf,← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
    rfl
  exact ⟨⟨_,_,eq2,orth b W w,nonsingular _ _ f⟩,proj b W w⟩

def basisCols (U : Submodule ℝ V) := colsOf b U (stdOrthonormalBasis ℝ U)

def index (U W : Submodule ℝ V) (h : IsCompl U W) :
    (Fin (finrank ℝ U) ⊕ Fin (finrank ℝ W)) ≃ Fin n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      Submodule.finrank_add_eq_of_isCompl h,finrank_eq_card_basis b.toBasis,Fintype.card_fin])

theorem complementary (U W : Submodule ℝ V) (h : IsCompl U W) :
    (VolumeBound.cols ((basisCols b U).submatrix (index b U W h) id)
      ((basisCols b W).submatrix (index b U W h) id)).det ≠ 0 := by
  let e := index b U W h
  let g := U.prodEquivOfIsCompl W h
  let a := (stdOrthonormalBasis ℝ U).toBasis.prod (stdOrthonormalBasis ℝ W).toBasis
  convert nonsingular a (b.toBasis.reindex e.symm) g using 2
  ext i j
  cases j <;> simp [VolumeBound.cols, basisCols,colsOf,LinearMap.toMatrix_apply, a,g,e]


/-- The positive and negative jumps match in reverse order. The
corresponding two upper cuts form complementary subspaces. -/
structure Opposite (p q : Flag V) where
  matchCuts : Fin p.levels ≃ Fin q.levels
  weights : ∀ i, q.w (matchCuts i) = p.w i
  offsets : p.offset + q.offset = -(∑ i, p.w i)
  split : ∀ i, IsCompl (p.U i) (q.U (matchCuts i))

def acted (e : V ≃ₗ[ℝ] V) (p : Flag V) : Flag V where
  levels := p.levels
  offset := p.offset
  w := p.w
  hw := p.hw
  U i := push e (p.U i)
  hu := fun _ _ le => Submodule.map_mono (p.hu le)

omit [FiniteDimensional ℝ V] in
theorem invariant (e : V ≃ₗ[ℝ] V) (p q : Flag V) :
    pair (acted e p) (acted e q) = pair p q := by
  have h (U : Submodule ℝ V) : finrank ℝ (push e U) = finrank ℝ U :=
    (e.submoduleMap U).finrank_eq.symm
  have l (U W : Submodule ℝ V) : finrank ℝ ↥(push e U ⊓ push e W) = finrank ℝ ↥(U ⊓ W) := by
    rw [push,push,← Submodule.map_inf _ e.injective]
    exact h _
  simp only [pair,acted,TraceCut.joint,h,l]

variable {p q : Flag V}

def pack (o : Opposite p q) (i : Fin p.levels) : CutPair n where
  k := finrank ℝ (p.U i)
  l := finrank ℝ (q.U (o.matchCuts i))
  w := (1/7) * p.w i
  hw := mul_nonneg (by norm_num) (p.hw i)
  U := basisCols b (p.U i)
  W := basisCols b (q.U (o.matchCuts i))
  e := index b _ _ (o.split i)
  base := complementary b _ _ (o.split i)

theorem oneCut (o : Opposite p q) (i : Fin p.levels) (x : MomentBalance.graph n) :
    ∃ a : Bases (pack b o i) (first x), contribution a =
      (1/7 : ℝ) • (p.w i • (TraceCut.proj b (push (move b x) (p.U i)) +
        TraceCut.proj b (push (move b x) (q.U (o.matchCuts i))) - 1)) := by
  obtain ⟨d,hd⟩ := qr b (p.U i) (stdOrthonormalBasis ℝ _) x
  obtain ⟨f,hf⟩ := qr b (q.U (o.matchCuts i)) (stdOrthonormalBasis ℝ _) x
  refine ⟨⟨d,f⟩,?_⟩
  rw [← hd,← hf,smul_smul]
  rfl

theorem onePair (o : Opposite p q) (x : MomentBalance.graph n) :
    ∃ a : ∀ i, Bases (pack b o i) (first x), ∑ i, contribution (a i) =
      (1/7 : ℝ) • (mat b (acted (move b x) p) + mat b (acted (move b x) q)) := by
  choose a ha using fun i => oneCut b o i x
  refine ⟨a,?_⟩
  have rew : ∑ j, q.w j • TraceCut.proj b (push (move b x) (q.U j)) =
      ∑ i, p.w i • TraceCut.proj b (push (move b x) (q.U (o.matchCuts i))) := by
    rw [← Equiv.sum_comp o.matchCuts]
    simp only [o.weights]
  simp only [ha,← Finset.smul_sum,mat,acted,TraceCut.representative,TraceCut.spectral,
    TraceCut.jumps,rew]
  congr 1
  simp only [smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_smul]
  have c : p.offset • (1 : Ambient n) + q.offset • (1 : Ambient n) =
      -((∑ i, p.w i) • (1 : Ambient n)) := by rw [← add_smul,o.offsets,neg_smul]
  rw [show q.offset • (1 : Ambient n) =
    -((∑ i, p.w i) • (1 : Ambient n)) - p.offset • (1 : Ambient n) from by
      rw [← c]; abel]
  abel

def certificates (P N : Family V) (σ : Equiv.Perm (Fin 7))
    (o : ∀ i, Opposite (P (σ i)) (N i)) (z : Σ i, Fin (P (σ i)).levels) :=
  pack b (o z.1) z.2

/-- Only a matching is needed, so the total weight at each jump is 1/7
times that jump's weight. All displays come from the original subspaces. -/
theorem resolve (P N : Family V) (σ : Equiv.Perm (Fin 7))
    (o : ∀ i, Opposite (P (σ i)) (N i)) (x : MomentBalance.graph n) :
    ∃ a : ∀ i, Bases (certificates b P N σ o i) (first x),
      ∑ i, contribution (a i) = Matrix.of (FanoGap.residual
        (rows b (fun i => acted (move b x) (P i))) (rows b (fun i => acted (move b x) (N i)))) := by
  choose f hf using fun i => onePair b (o i) x
  refine ⟨fun z => f z.1 z.2,?_⟩
  rw [Fintype.sum_sigma]
  simp only [hf,← Finset.smul_sum, Finset.sum_add_distrib]
  rw [Equiv.sum_comp σ (fun i => mat b (acted (move b x) (P i)))]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sum_apply,Matrix.of_apply,
    FanoGap.residual,FanoGap.mean,rows,entry]
  ring


include b in
/-- Only a single family of actual flags is used. The QR displays
and their resolution identity are constructed inside the proof. -/
theorem rawGap [NeZero n] (P N : Family V) (W : Totals V)
    (σ : Equiv.Perm (Fin 7)) (o : ∀ i, Opposite (P (σ i)) (N i))
    (pos : ∀ i, pair (P i) (P i) = 1) (neg : ∀ i, pair (N i) (N i) = 1)
    (totals : ∀ i j, pair (W i j) (W i j) = 2)
    (incident : ∀ i, 0 ≤ pair (P i) (N i) ∧
      0 ≤ pair (P (i+1)) (N i) ∧ 0 ≤ pair (P (i+3)) (N i))
    (inside : contained P W) :
    3/140 < averageCost W := by
  choose a ha using resolve b P N σ o
  apply complementaryGap b
    (fun x i => acted (move b x) (P i)) (fun x i => acted (move b x) (N i))
    (fun x i j => acted (move b x) (W i j)) (certificates b P N σ o) a ha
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

#print axioms qr
#print axioms complementary
#print axioms invariant
#print axioms resolve
#print axioms rawGap
end
end Graviterra.Resolution
