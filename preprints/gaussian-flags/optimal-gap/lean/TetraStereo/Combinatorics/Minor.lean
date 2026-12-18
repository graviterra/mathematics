import TetraStereo.Combinatorics.Resolution
import TetraStereo.Combinatorics.Spectator
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! A single vector of logarithmic column weights lower bounds the
transported log-volume of every subset, up to constants independent
of the transport. We use the corresponding principal minors of a
triangular change of basis. -/
namespace Graviterra.Minor
open Matrix Module CommonMetric Resolution VolumeBound SignedRank InnerProductSpace
noncomputable section
variable {n k : ℕ}

theorem diagonal {R : Ambient n} (h : R.BlockTriangular id) (hn : R.det ≠ 0) :
    (∀ i, R i i ≠ 0) ∧ (∑ i, Real.log (R i i)) = Real.log R.det := by
  rw [det_of_upperTriangular h] at hn ⊢
  exact ⟨fun i => Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i),
    (Real.log_prod (Finset.prod_ne_zero_iff.mp hn)).symm⟩

theorem restrict {R : Ambient n} (h : R.BlockTriangular id) (hn : R.det ≠ 0)
    (e : Fin k ↪o Fin n) :
    (R.submatrix e e).det ≠ 0 ∧
    (∑ i, Real.log (R (e i) (e i))) = Real.log (R.submatrix e e).det := by
  have t : (R.submatrix e e).BlockTriangular id := fun _ _ lt => h (e.strictMono lt)
  have nz : (R.submatrix e e).det ≠ 0 := by
    rw [det_of_upperTriangular t]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (diagonal h hn).1 (e i)
  exact ⟨nz,(diagonal t nz).2⟩

/-- A minor in orthonormal coordinates can cost at most a factorial
in absolute determinant. This slack is independent of the metric. -/
theorem control (O : Ambient n) (ho : Oᵀ * O = 1) (e : Fin k → Fin n)
    {M : BasisCols n k} (d : QR M) (C : Ambient k)
    (hne : ((O * (M*C)).submatrix e id).det ≠ 0) :
    Real.log ((O * (M*C)).submatrix e id).det ≤ logVol M +
      (Real.log C.det + Real.log (Fintype.card (Equiv.Perm (Fin k)) : ℝ)) := by
  have eq : (O * (M*C)).submatrix e id = (O*d.Q).submatrix e id * (d.R*C) := by
    conv_lhs => rw [d.eq]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (O*d.Q)]
    ext i j
    simp [Matrix.mul_apply]
  have orth : (O*d.Q)ᵀ * (O*d.Q) = 1 := by
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc d.Qᵀ,ho,Matrix.mul_one,d.orth]
  rw [eq,det_mul,det_mul] at hne ⊢
  obtain ⟨ha,hbc⟩ := mul_ne_zero_iff.mp hne
  have hc := (mul_ne_zero_iff.mp hbc).2
  have z := Real.log_le_log (abs_pos.mpr ha)
    (detBound _ (fun i j => entry _ orth (e i) j))
  rw [Real.log_abs] at z
  have vl : logVol M = Real.log d.R.det := (congrArg logVol d.eq).trans (volume _ _ d.orth d.inv)
  rw [Real.log_mul ha hbc,Real.log_mul d.inv hc,vl]
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
variable (b : OrthonormalBasis (Fin n) ℝ V) (a : Basis (Fin n) ℝ V)

theorem triangular (x : MomentBalance.graph n) :
    ∃ O : Ambient n, Oᵀ * O = 1 ∧
      (O * (first x * b.toBasis.toMatrix a)).BlockTriangular id := by
  let f := fun i => move b x (a i)
  have h := finrank_eq_card_basis a
  let u := gramSchmidtOrthonormalBasis h f
  let O := u.toBasis.toMatrix b
  refine ⟨O,?_,?_⟩
  · simpa only [O,Matrix.conjTranspose_eq_transpose_of_trivial] using
      u.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have eq : O * (first x * b.toBasis.toMatrix a) = u.toBasis.toMatrix f := by
    change u.toBasis.toMatrix b.toBasis * _ = _
    rw [← move_matrix b x,linearMap_toMatrix_mul_basis_toMatrix,
      basis_toMatrix_mul_linearMap_toMatrix]
    ext i j
    exact LinearMap.toMatrix_apply a u.toBasis (move b x).toLinearMap i j
  rw [eq]
  exact gramSchmidtOrthonormalBasis_inv_blockTriangular h f

omit [FiniteDimensional ℝ V] in
theorem exactTotal (x : MomentBalance.graph n) (O : Ambient n) (ho : Oᵀ * O = 1) :
    (O * (first x * b.toBasis.toMatrix a)).det ≠ 0 ∧
    Real.log (O * (first x * b.toBasis.toMatrix a)).det =
      Real.log (first x).det + Real.log (b.toBasis.toMatrix a).det := by
  have ne : (first x).det ≠ 0 := by rw [← move_matrix b x]; exact nonsingular _ _ _
  have ha : (b.toBasis.toMatrix a).det ≠ 0 :=
    det_ne_zero_of_right_inverse (b.toBasis.toMatrix_mul_toMatrix_flip a)
  have o : O.det * O.det = 1 := by
    have e := congrArg Matrix.det ho
    rwa [det_mul,det_transpose,det_one] at e
  have on : O.det ≠ 0 := fun h => by simp [h] at o
  have l : Real.log O.det = 0 := by
    have t := congrArg Real.log o
    rw [Real.log_mul on on,Real.log_one] at t
    linarith
  rw [det_mul,det_mul,Real.log_mul on (mul_ne_zero ne ha),Real.log_mul ne ha,l,zero_add]
  exact ⟨mul_ne_zero on (mul_ne_zero ne ha),rfl⟩

#print axioms restrict
#print axioms control
#print axioms triangular
#print axioms exactTotal
end
end Graviterra.Minor

namespace Graviterra.Minor
open Matrix Module CommonMetric Resolution VolumeBound SignedRank
noncomputable section
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (b : OrthonormalBasis (Fin n) ℝ V) (a : Basis (Fin n) ℝ V) (s : Finset (Fin n))

def cut := Submodule.span ℝ (a '' (s : Set (Fin n)))

def indices : Fin (finrank ℝ (cut a s)) ↪o Fin n :=
  s.orderEmbOfFin (Spectator.columns a s).symm

def selected (j : Fin (finrank ℝ (cut a s))) : cut a s :=
  ⟨a (indices a s j),Submodule.subset_span
    ⟨indices a s j, s.orderEmbOfFin_mem _ j, rfl⟩⟩

variable [FiniteDimensional ℝ V]

def change := (stdOrthonormalBasis ℝ (cut a s)).toBasis.toMatrix (selected a s)

def loss := Real.log (change a s).det +
  Real.log (Fintype.card (Equiv.Perm (Fin (finrank ℝ (cut a s)))) : ℝ)

theorem columns :
    (b.toBasis.toMatrix a).submatrix id (indices a s) = basisCols b (cut a s) * change a s := by
  ext i j
  let u := (stdOrthonormalBasis ℝ (cut a s)).toBasis
  exact (congrFun (LinearMap.toMatrix_mulVec_repr u b.toBasis (cut a s).subtype
    (selected a s j)) i).symm

theorem matching (O g : Ambient n) :
    (O * (g * b.toBasis.toMatrix a)).submatrix (indices a s) (indices a s) =
    (O * ((g * basisCols b (cut a s)) * change a s)).submatrix (indices a s) id := by
  rw [Matrix.mul_assoc g,← columns]
  ext i j
  simp [Matrix.mul_apply]

theorem bound (x : MomentBalance.graph n) (O : Ambient n) (ho : Oᵀ * O = 1)
    (ht : (O * (first x * b.toBasis.toMatrix a)).BlockTriangular id) :
    (∑ i ∈ s, Real.log ((O * (first x * b.toBasis.toMatrix a)) i i)) ≤
      logVol (first x * basisCols b (cut a s)) + loss a s := by
  obtain ⟨hn,hlog⟩ := restrict ht (exactTotal b a x O ho).1 (indices a s)
  rw [matching] at hn hlog
  obtain ⟨d,_⟩ := qr b (cut a s) (stdOrthonormalBasis ℝ (cut a s)) x
  have sum (f : Fin n → ℝ) : (∑ i ∈ s, f i) = ∑ i, f (indices a s i) := by
    simpa [indices] using Finset.sum_map (Finset.univ : Finset (Fin (finrank ℝ (cut a s))))
      (indices a s).toEmbedding f
  rw [sum,hlog]
  exact control O ho _ d (change a s) hn

/-- Each change of metric yields one weight per column. Their sum
tracks the ambient determinant exactly. Every subset satisfies the
same log-volume bound with a correction fixed before changing metric. -/
theorem weights (x : MomentBalance.graph n) :
    ∃ h : Fin n → ℝ, (∑ i, h i) = Real.log (first x).det + Real.log (b.toBasis.toMatrix a).det ∧
      ∀ s : Finset (Fin n), (∑ i ∈ s, h i) ≤ logVol (first x * basisCols b
        (Submodule.span ℝ (a '' (s : Set (Fin n))))) + loss a s := by
  obtain ⟨O,ho,ht⟩ := triangular b a x
  obtain ⟨hne,e⟩ := exactTotal b a x O ho
  exact ⟨_, (diagonal ht hne).2.trans e,fun s => bound b a s x O ho ht⟩

#print axioms columns
#print axioms bound
#print axioms weights
end
end Graviterra.Minor
