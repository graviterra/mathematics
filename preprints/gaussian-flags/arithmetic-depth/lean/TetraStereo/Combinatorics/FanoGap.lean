import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact


/-! Differentiating the log volume at an orthonormal frame. -/
namespace Graviterra.GramVariation
open Matrix Equiv
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
theorem secondMove (σ : Perm ι) (h : σ ≠ 1) (i : ι) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! bad
  apply h
  ext j
  by_cases hj : j = i
  · subst j
    change σ i = i
    by_contra ne
    exact ne (σ.injective (bad _ ne))
  exact bad _ hj

/-- Derivative of determinant at the identity, by the permutation formula. -/
theorem variation (A : ℝ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (e : A 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => (A t).det) (trace B) 0 := by
  let f (σ : Perm ι) (t : ℝ) := ((Perm.sign σ : ℤ) : ℝ) * ∏ i, A t (σ i) i
  let b (σ : Perm ι) := if σ = 1 then trace B else 0
  have hd (σ : Perm ι) : HasDerivAt (f σ) (b σ) 0 := by
    have hp := HasDerivAt.fun_finset_prod (u := Finset.univ)
      (f := fun i t => A t (σ i) i) (f' := fun i => B (σ i) i)
      (fun i _ => h (σ i) i)
    have hh := hp.const_mul ((Perm.sign σ : ℤ) : ℝ)
    by_cases hs : σ = 1
    · subst σ
      simpa [f,b,e,trace] using hh
    have hz (i : ι) : (∏ j ∈ Finset.univ.erase i, A 0 (σ j) j) = 0 := by
      obtain ⟨j,hj,hne⟩ := secondMove σ hs i
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
        (by simp [e,hne])
    simpa [f,b,hs,hz] using hh
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (A := f) (A' := b) (fun σ _ => hd σ)
  simpa [det_apply',f,b] using hh

/-- A symmetric ambient variation gives the trace pairing with the
orthogonal projection Q Qᵀ. The log is half of the log Gram determinant. -/
theorem gram (Q : Matrix ι κ ℝ) (H : Matrix ι ι ℝ)
    (unit : Qᵀ * Q = 1) (symm : Hᵀ = H) :
    HasDerivAt (fun t : ℝ => Real.log
      ((((1 + t • H)*Q)ᵀ * ((1 + t • H)*Q)).det) / 2) (trace (H * (Q * Qᵀ))) 0 := by
  let B := Qᵀ * (H * Q)
  let C := (H*Q)ᵀ * (H*Q)
  let A := fun t : ℝ => ((1 + t • H)*Q)ᵀ * ((1 + t • H)*Q)
  have e : A 0 = 1 := by simp [A,unit]
  have ex (t : ℝ) : A t = 1 + t • (B+B) + (t*t) • C := by
    simp only [A,B,C,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,transpose_add,transpose_smul,
      Matrix.mul_add, Matrix.mul_smul, transpose_mul, symm, Matrix.mul_assoc, unit,
      smul_add, smul_smul]
    abel
  have h (i j : κ) : HasDerivAt (fun t => A t i j) ((B+B) i j) 0 := by
    have q := hasDerivAt_id' (0 : ℝ)
    have z := ((hasDerivAt_const (0:ℝ) ((1 : Matrix κ κ ℝ) i j)).add
      (q.mul_const ((B+B) i j))).add ((q.mul q).mul_const (C i j))
    simpa [ex,add_apply,mul_add,Pi.add_def] using z
  have a := variation A (B+B) e h
  have l := (a.log (by simp [e])).div_const 2
  have tr : trace B = trace (H * (Q * Qᵀ)) := by
    unfold B
    rw [trace_mul_comm,Matrix.mul_assoc]
  have goal : (trace (B+B) / (A 0).det) / 2 = trace (H * (Q * Qᵀ)) := by
    rw [e,det_one,trace_add,tr]
    ring
  rw [goal] at l
  exact l

def logVol (U : Matrix ι κ ℝ) := Real.log (Uᵀ * U).det / 2

/-- Removing a fixed change of basis in a transported cut. -/
theorem factor (Q : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (H : Matrix ι ι ℝ)
    (unit : Qᵀ * Q = 1) (inv : R.det ≠ 0) (symm : Hᵀ = H) :
    HasDerivAt (fun t : ℝ => logVol ((1 + t • H)*(Q*R))) (trace (H * (Q * Qᵀ))) 0 := by
  let B := fun t : ℝ => (1 + t • H)*Q
  have c : Continuous (fun t => ((B t)ᵀ * B t).det) := by
    apply Continuous.matrix_det
    unfold B
    fun_prop
  have ne : ∀ᶠ t in nhds (0:ℝ), ((B t)ᵀ * B t).det ≠ 0 :=
    c.continuousAt.eventually_ne (by simp [B,unit])
  refine ((gram Q H unit symm).add_const (Real.log R.det)).congr_of_eventuallyEq ?_
  filter_upwards [ne] with t ht
  change logVol ((1+t • H)*(Q*R)) = Real.log ((B t)ᵀ * B t).det / 2 + Real.log R.det
  rw [← Matrix.mul_assoc]
  change logVol (B t * R) = _
  unfold logVol
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Rᵀ,
    det_mul,det_mul,det_transpose,Real.log_mul (mul_ne_zero inv ht) inv,Real.log_mul inv ht]
  ring

/-- A full-dimensional term can be used for the offset.
The first variation in the direction of the sum is its squared norm. -/
theorem potential {α : Type*} [Fintype α] (k : α → ℕ)
    (w : α → ℝ) (Q : ∀ a, Matrix ι (Fin (k a)) ℝ)
    (R : ∀ a, Matrix (Fin (k a)) (Fin (k a)) ℝ) (H : Matrix ι ι ℝ)
    (unit : ∀ a, (Q a)ᵀ * Q a = 1) (inv : ∀ a, (R a).det ≠ 0)
    (res : ∑ a, w a • (Q a * (Q a)ᵀ) = H) :
    HasDerivAt (fun t : ℝ => ∑ a, w a * logVol ((1 + t • H)*(Q a*R a)))
      (∑ i, ∑ j, (H i j)^2) 0 := by
  have s : Hᵀ = H := by
    rw [← res]
    simp only [transpose_sum,transpose_smul,transpose_mul,transpose_transpose]
  have e : ∑ a, w a * trace (H * (Q a * (Q a)ᵀ)) = ∑ i, ∑ j, (H i j)^2 := by
    calc
      _ = trace (H * ∑ a, w a • (Q a * (Q a)ᵀ)) := by
        simp only [Matrix.mul_sum,trace_sum,Matrix.mul_smul,trace_smul,smul_eq_mul]
      _ = trace (H * Hᵀ) := by rw [res,s]
      _ = _ := by simp [trace,Matrix.mul_apply,sq]
  rw [← e]
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun a t => w a * logVol ((1+t • H)*(Q a*R a)))
    (fun a _ => (factor (Q a) (R a) H (unit a) (inv a) s).const_mul (w a))

#print axioms variation
#print axioms gram
#print axioms factor
#print axioms potential
end
end Graviterra.GramVariation

/-! A uniform lower bound for the complementary-pair potential.
The orthonormal frames for the two transported spaces can be chosen
independently. The number of permutations is a sufficient determinant
bound, with no conditioning constant required for these frames. -/

namespace Graviterra.VolumeBound
noncomputable section
open Matrix Real

variable {ι m n : Type*}

/-- Horizontal concatenation. -/
def cols (U : Matrix ι m ℝ) (W : Matrix ι n ℝ) : Matrix ι (m ⊕ n) ℝ :=
  Matrix.of fun i => Sum.elim (U i) (W i)

/-- The squared volume is a Gram determinant. -/
def logVol [Fintype ι] [Fintype m] [DecidableEq m] (U : Matrix ι m ℝ) : ℝ :=
  log (Uᵀ * U).det / 2

theorem detBound [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : ∀ i j, |A i j| ≤ 1) :
    |A.det| ≤ (Fintype.card (Equiv.Perm ι) : ℝ) := by
  rw [Matrix.det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one,
        one_mul, Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)
    _ = _ := by simp

theorem entry [Fintype ι] [DecidableEq m] (U : Matrix ι m ℝ)
    (h : Uᵀ * U = 1) (i : ι) (j : m) : |U i j| ≤ 1 := by
  have e : (∑ k, U k j * U k j) = 1 := by
    simpa only [mul_apply, transpose_apply, one_apply_eq] using
      congrArg (fun M : Matrix m m ℝ => M j j) h
  rw [abs_le_one_iff_mul_self_le_one, ← e]
  exact Finset.single_le_sum (f := fun k => U k j * U k j)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem volume [Fintype ι] [Fintype m] [DecidableEq m]
    (U : Matrix ι m ℝ) (B : Matrix m m ℝ)
    (h : Uᵀ * U = 1) (hb : B.det ≠ 0) :
    logVol (U * B) = log B.det := by
  unfold logVol
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Bᵀ Uᵀ, h,
    Matrix.mul_one, det_mul, det_transpose, Real.log_mul hb hb]
  linarith

theorem factor [Fintype m] [Fintype n]
    (g : Matrix (m ⊕ n) (m ⊕ n) ℝ)
    (U A : Matrix (m ⊕ n) m ℝ) (W C : Matrix (m ⊕ n) n ℝ)
    (B : Matrix m m ℝ) (D : Matrix n n ℝ)
    (hu : g * U = A * B) (hw : g * W = C * D) :
    g * cols U W = cols A C * fromBlocks B 0 0 D := by
  ext i j
  cases j with
  | inl j =>
    simpa [cols, mul_apply, Fintype.sum_sum_type] using
      congrArg (fun M : Matrix (m ⊕ n) m ℝ => M i j) hu
  | inr j =>
    simpa [cols, mul_apply, Fintype.sum_sum_type] using
      congrArg (fun M : Matrix (m ⊕ n) n ℝ => M i j) hw

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def penalty (U : Matrix (m ⊕ n) m ℝ) (W : Matrix (m ⊕ n) n ℝ)
    (g : Matrix (m ⊕ n) (m ⊕ n) ℝ) :=
  logVol (g*U) + logVol (g*W) - log g.det

def floorValue (U : Matrix (m ⊕ n) m ℝ) (W : Matrix (m ⊕ n) n ℝ) :=
  log (cols U W).det - log (Fintype.card (Equiv.Perm (m ⊕ n)) : ℝ)

/-- A pair of QR displays. The original columns are complementary,
but their two transported orthonormal frames need not be mutually orthogonal. -/
structure Display (U : Matrix (m ⊕ n) m ℝ) (W : Matrix (m ⊕ n) n ℝ)
    (g : Matrix (m ⊕ n) (m ⊕ n) ℝ) where
  A : Matrix (m ⊕ n) m ℝ
  C : Matrix (m ⊕ n) n ℝ
  B : Matrix m m ℝ
  D : Matrix n n ℝ
  first : g * U = A * B
  second : g * W = C * D
  orthA : Aᵀ * A = 1
  orthC : Cᵀ * C = 1

theorem lower (U : Matrix (m ⊕ n) m ℝ) (W : Matrix (m ⊕ n) n ℝ)
    (g : Matrix (m ⊕ n) (m ⊕ n) ℝ)
    (base : (cols U W).det ≠ 0) (inv : g.det ≠ 0) (d : Display U W g) :
    floorValue U W ≤ penalty U W g := by
  have e := congrArg Matrix.det (factor g U d.A W d.C d.B d.D d.first d.second)
  rw [det_mul,det_mul,det_fromBlocks_zero₂₁] at e
  have he : (cols d.A d.C).det * (d.B.det * d.D.det) ≠ 0 := by
    rw [← e]
    exact mul_ne_zero inv base
  obtain ⟨ha, hbd⟩ := mul_ne_zero_iff.mp he
  obtain ⟨hb, hd⟩ := mul_ne_zero_iff.mp hbd
  have l := congrArg Real.log e
  rw [Real.log_mul inv base, Real.log_mul ha hbd, Real.log_mul hb hd] at l
  have b := detBound (cols d.A d.C) (by
    intro i j
    cases j with
    | inl j => exact entry _ d.orthA i j
    | inr j => exact entry _ d.orthC i j)
  have r := Real.log_le_log (abs_pos.mpr ha) b
  rw [Real.log_abs] at r
  unfold floorValue penalty
  rw [d.first,d.second,volume _ _ d.orthA hb,volume _ _ d.orthC hd]
  linarith

/-- Index all complementary cuts, including the positive weights of
the jumps. Block dimensions may vary. The lower bound is independent
of the state x and of the choices of orthonormal frames. -/
theorem weighted {X α : Type*} [Fintype α] (k l : α → ℕ)
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (U : ∀ i, Matrix (Fin (k i) ⊕ Fin (l i)) (Fin (k i)) ℝ)
    (W : ∀ i, Matrix (Fin (k i) ⊕ Fin (l i)) (Fin (l i)) ℝ)
    (g : X → ∀ i, Matrix (Fin (k i) ⊕ Fin (l i)) (Fin (k i) ⊕ Fin (l i)) ℝ)
    (base : ∀ i, (cols (U i) (W i)).det ≠ 0)
    (inv : ∀ x i, (g x i).det ≠ 0)
    (d : ∀ x i, Display (U i) (W i) (g x i)) :
    ∃ c : ℝ, ∀ x, c ≤ ∑ i, w i * penalty (U i) (W i) (g x i) := by
  refine ⟨∑ i, w i * floorValue (U i) (W i), fun x => ?_⟩
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (lower _ _ _ (base i) (inv x i) (d x i)) (hw i)

#print axioms detBound
#print axioms factor
#print axioms lower
#print axioms weighted
end
end Graviterra.VolumeBound

namespace Graviterra.CommonMetric
open Matrix VolumeBound
noncomputable section
variable {n k l : ℕ}
abbrev Ambient (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev BasisCols (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ

structure QR (M : BasisCols n k) where
  Q : BasisCols n k
  R : Ambient k
  eq : M = Q * R
  orth : Qᵀ * Q = 1
  inv : R.det ≠ 0

theorem QR.nonzero {M : BasisCols n k} (d : QR M) : (Mᵀ*M).det ≠ 0 := by
  have e := d.eq
  calc
    _ = (d.Rᵀ * d.R).det := by
      calc
        _ = ((d.Q*d.R)ᵀ * (d.Q*d.R)).det := by rw [← e]
        _ = _ := by rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc d.Rᵀ,d.orth,
          Matrix.mul_one]
    _ ≠ 0 := by rw [det_mul,det_transpose]; exact mul_ne_zero d.inv d.inv

theorem reindexVolume {m : Type*} [Fintype m] (e : m ≃ Fin n) (M : BasisCols n k) :
    logVol (M.submatrix e id) = logVol M := by
  rw [logVol,transpose_submatrix,submatrix_mul_equiv,submatrix_id_id,logVol]

theorem changeRows {m : Type*} [Fintype m] (e : m ≃ Fin n)
    (M : BasisCols n k) (B : Ambient k) :
    (M * B).submatrix e id = M.submatrix e id * B := by
  ext i j
  simp [submatrix_apply, Matrix.mul_apply]

def value (g : Ambient n) (U : BasisCols n k) (W : BasisCols n l) :=
  logVol (g*U) + logVol (g*W) - Real.log g.det

theorem bound (g : Ambient n) (U : BasisCols n k) (W : BasisCols n l)
    (e : Fin k ⊕ Fin l ≃ Fin n)
    (base : (cols (U.submatrix e id) (W.submatrix e id)).det ≠ 0)
    (inv : g.det ≠ 0) (d : QR (g*U)) (f : QR (g*W)) :
    floorValue (U.submatrix e id) (W.submatrix e id) ≤ value g U W := by
  have dis : Display (U.submatrix e id) (W.submatrix e id) (g.submatrix e e) :=
    { A := d.Q.submatrix e id
      B := d.R
      C := f.Q.submatrix e id
      D := f.R
      first := by
        rw [submatrix_mul_equiv, ← changeRows]
        exact congrArg (fun M : BasisCols n k => M.submatrix e id) d.eq
      second := by
        rw [submatrix_mul_equiv, ← changeRows]
        exact congrArg (fun M : BasisCols n l => M.submatrix e id) f.eq
      orthA := by rw [transpose_submatrix,submatrix_mul_equiv,submatrix_id_id,d.orth]
      orthC := by rw [transpose_submatrix,submatrix_mul_equiv,submatrix_id_id,f.orth] }
  have b := lower _ _ _ base (by rw [det_submatrix_equiv_self]; exact inv) dis
  unfold penalty at b
  rw [submatrix_mul_equiv, submatrix_mul_equiv, reindexVolume, reindexVolume,
    det_submatrix_equiv_self] at b
  exact b

theorem diffVol (g H : Ambient n) (U : BasisCols n k)
    (d : QR (g*U)) (symm : Hᵀ = H) :
    HasDerivAt (fun t : ℝ => logVol (((1+t • H)*g)*U))
      (trace (H*(d.Q*d.Qᵀ))) 0 := by
  have a := GramVariation.factor d.Q d.R H d.orth d.inv symm
  rw [← d.eq] at a
  simp only [Matrix.mul_assoc]
  exact a

theorem diffDet (g H : Ambient n) (inv : g.det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ((1+t • H)*g).det) (trace H) 0 := by
  have h : HasDerivAt (fun t : ℝ => (1+t • H).det) (trace H) 0 := by
    apply GramVariation.variation _ H (by simp)
    intro i j
    simpa [Pi.add_def] using
      (hasDerivAt_const (0:ℝ) ((1:Ambient n) i j)).add ((hasDerivAt_id' (0:ℝ)).mul_const (H i j))
  have a := (h.mul_const g.det).log (by simpa using inv)
  simp only [det_mul]
  simpa [inv] using a

theorem variation (g H : Ambient n) (U : BasisCols n k) (W : BasisCols n l)
    (inv : g.det ≠ 0) (symm : Hᵀ = H) (d : QR (g*U)) (f : QR (g*W)) :
    HasDerivAt (fun t : ℝ => value ((1+t • H)*g) U W)
      (trace (H*(d.Q*d.Qᵀ + f.Q*f.Qᵀ - 1))) 0 := by
  rw [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,trace_sub,trace_add]
  exact ((diffVol _ _ _ d symm).add (diffVol _ _ _ f symm)).sub (diffDet _ _ inv)


structure CutPair (n : ℕ) where
  k : ℕ
  l : ℕ
  w : ℝ
  hw : 0 ≤ w
  U : BasisCols n k
  W : BasisCols n l
  e : Fin k ⊕ Fin l ≃ Fin n
  base : (cols (U.submatrix e id) (W.submatrix e id)).det ≠ 0

structure Bases (c : CutPair n) (g : Ambient n) where
  d : QR (g*c.U)
  f : QR (g*c.W)

def total {α : Type*} [Fintype α] (c : α → CutPair n) (g : Ambient n) :=
  ∑ i, (c i).w * value g (c i).U (c i).W

def contribution {c : CutPair n} {g : Ambient n} (B : Bases c g) :=
  c.w • (B.d.Q * B.d.Qᵀ + B.f.Q * B.f.Qᵀ - 1)

theorem contVol {X : Type*} [TopologicalSpace X] (g : X → Ambient n)
    (cg : Continuous g) (U : BasisCols n k) (d : ∀ x, QR (g x * U)) :
    Continuous (fun x => logVol (g x * U)) := by
  have h : Continuous (fun x => ((g x * U)ᵀ * (g x * U)).det) := by
    fun_prop
  exact (h.log fun x => (d x).nonzero).div_const _

variable {α : Type*} [Fintype α] {X : Type*}

theorem cont [TopologicalSpace X] (c : α → CutPair n) (g : X → Ambient n)
    (cg : Continuous g) (inv : ∀ x, (g x).det ≠ 0) (b : ∀ x i, Bases (c i) (g x)) :
    Continuous (fun x => total c (g x)) := by
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul (((contVol g cg (c i).U (fun x => (b x i).d)).add
    (contVol g cg (c i).W (fun x => (b x i).f))).sub (cg.matrix_det.log inv))

theorem lowerBound (c : α → CutPair n) (g : X → Ambient n)
    (inv : ∀ x, (g x).det ≠ 0) (b : ∀ x i, Bases (c i) (g x)) :
    ∃ C, ∀ x, C ≤ total c (g x) := by
  refine ⟨∑ i, (c i).w * floorValue ((c i).U.submatrix (c i).e id)
    ((c i).W.submatrix (c i).e id), fun x => ?_⟩
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (bound _ _ _ (c i).e (c i).base (inv x) (b x i).d (b x i).f) (c i).hw

theorem totalDerivative (c : α → CutPair n) (g H : Ambient n)
    (inv : g.det ≠ 0) (b : ∀ i, Bases (c i) g) (eq : ∑ i, contribution (b i) = H) :
    HasDerivAt (fun t : ℝ => total c ((1+t • H)*g))
      (∑ i, ∑ j, (H i j)^2) 0 := by
  have s : Hᵀ = H := by
    rw [← eq]
    simp only [contribution,transpose_sum,transpose_smul,transpose_sub,
      transpose_add,transpose_one,transpose_mul,transpose_transpose]
  have he : (∑ i, (c i).w * trace (H * ((b i).d.Q * (b i).d.Qᵀ +
      (b i).f.Q * (b i).f.Qᵀ - 1))) = ∑ i, ∑ j, (H i j)^2 := by
    calc
      _ = trace (H * ∑ i, contribution (b i)) := by
        simp only [contribution,Matrix.mul_sum,trace_sum,Matrix.mul_smul,trace_smul,smul_eq_mul]
      _ = trace (H * Hᵀ) := by rw [eq,s]
      _ = _ := by simp [trace,Matrix.mul_apply,sq]
  rw [← he]
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i t => (c i).w * value ((1+t • H)*g) (c i).U (c i).W)
    (fun i _ => (variation _ _ _ _ inv s (b i).d (b i).f).const_mul (c i).w)

#print axioms bound
#print axioms variation
#print axioms cont
#print axioms lowerBound
#print axioms totalDerivative
end
end Graviterra.CommonMetric

/-! A coercive perturbation gives approximate balance without assuming the
unperturbed functional has a minimum. The curve through each point is only
required to have the two displayed scalar first variations. -/

namespace Graviterra.MomentBalance
noncomputable section

variable {X : Type*} [TopologicalSpace X] [Nonempty X]

theorem minimize (F R : X → ℝ) (hF : Continuous F) (hR : Continuous R)
    (lb : ∃ C, ∀ x, C ≤ F x)
    (compact : ∀ t, IsCompact {x | R x ≤ t}) {η : ℝ} (hη : 0 < η) :
    ∃ x, ∀ y, F x + η * R x ≤ F y + η * R y := by
  obtain ⟨C,hC⟩ := lb
  obtain ⟨u⟩ := ‹Nonempty X›
  let G := fun x => F x + η * R x
  let t := (G u - C) / η
  have cg : Continuous G := hF.add (continuous_const.mul hR)
  have mem (y) (h : G y ≤ G u) : y ∈ {x | R x ≤ t} := by
    change R y ≤ (G u - C) / η
    rw [le_div_iff₀ hη]
    change F y + η * R y ≤ G u at h
    linarith [hC y]
  obtain ⟨x,_,hx⟩ := (compact t).exists_isMinOn ⟨u,mem u le_rfl⟩ cg.continuousOn
  refine ⟨x,fun y => ?_⟩
  have hb := isMinOn_iff.mp hx
  rcases le_total (G y) (G u) with p|p
  · exact hb y (mem y p)
  · exact (hb u (mem u le_rfl)).trans p

/-- The first variation of F in a chosen direction is the square of the
imbalance. Its possible cancellation by the penalty is at most twice
the imbalance times the penalty coefficient. -/
theorem balance (F R m : X → ℝ) (hF : Continuous F) (hR : Continuous R)
    (lb : ∃ C, ∀ x, C ≤ F x)
    (compact : ∀ t, IsCompact {x | R x ≤ t})
    (variation : ∀ x, ∃ (γ : ℝ → X) (v : ℝ), γ 0 = x ∧
      HasDerivAt (fun t => F (γ t)) (m x ^ 2) 0 ∧
      HasDerivAt (fun t => R (γ t)) v 0 ∧ |v| ≤ 2*m x)
    {η : ℝ} (hη : 0 < η) :
    ∃ x, m x ≤ 2*η := by
  obtain ⟨x,hx⟩ := minimize F R hF hR lb compact hη
  obtain ⟨γ,v,hγ,hf,hr,hv⟩ := variation x
  have h : IsLocalMin (fun t => F (γ t) + η * R (γ t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change F (γ 0) + η * R (γ 0) ≤ F (γ t) + η * R (γ t)
    rw [hγ]
    exact hx (γ t)
  have stat := h.hasDerivAt_eq_zero (hf.add (hr.const_mul η))
  refine ⟨x,?_⟩
  by_contra! bad
  have neg := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hη.le
  have pos : 0 < m x := by linarith
  nlinarith only [stat,neg,mul_pos pos (sub_pos.mpr bad)]


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E]

omit [Nonempty X] [InnerProductSpace ℝ E] in
/-- For the graph g ↦ (g,g⁻¹), use Euclidean coordinates on the two
flattened matrices. Closedness and avoidance of zero are all that the
logarithmic penalty needs. -/
theorem compactPenalty (ι : X → E) (emb : Topology.IsClosedEmbedding ι)
    (hne : ∀ x, ι x ≠ 0) (t : ℝ) :
    IsCompact {x | Real.log (‖ι x‖ ^ 2) ≤ t} := by
  have cont : Continuous (fun x => Real.log (‖ι x‖ ^ 2)) :=
    (emb.continuous.norm.pow 2).log fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne x))
  refine (emb.isCompact_preimage (isCompact_closedBall (0:E) (Real.exp t+1))).of_isClosed_subset
    (isClosed_le cont continuous_const) ?_
  intro x hx
  change Real.log (‖ι x‖ ^ 2) ≤ t at hx
  have bound := (Real.log_le_iff_le_exp
    (pow_pos (norm_pos_iff.mpr (hne x)) 2)).mp hx
  change ι x ∈ Metric.closedBall (0:E) (Real.exp t+1)
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [sq_nonneg (‖ι x‖ - 1)]

/-- For a velocity of relative size at most m, the logarithmic
penalty has derivative of absolute value at most twice m. -/
theorem logBalance (F m : X → ℝ) (hF : Continuous F)
    (lb : ∃ C, ∀ x, C ≤ F x)
    (ι : X → E) (emb : Topology.IsClosedEmbedding ι) (hne : ∀ x, ι x ≠ 0)
    (variation : ∀ x, ∃ (γ : ℝ → X) (v : E), γ 0 = x ∧
      HasDerivAt (fun t => F (γ t)) (m x ^ 2) 0 ∧
      HasDerivAt (fun t => ι (γ t)) v 0 ∧ ‖v‖ ≤ m x * ‖ι x‖)
    {η : ℝ} (hη : 0 < η) :
    ∃ x, m x ≤ 2*η := by
  have cont : Continuous (fun x => Real.log (‖ι x‖ ^ 2)) :=
    (emb.continuous.norm.pow 2).log fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne x))
  refine balance F _ m hF cont lb (compactPenalty ι emb hne) ?_ hη
  intro x
  obtain ⟨γ,v,hγ,hf,ht,hv⟩ := variation x
  have hn := pow_pos (norm_pos_iff.mpr (hne (γ 0))) 2
  have ef := ht.norm_sq.log hn.ne'
  refine ⟨γ,_,hγ,hf,ef,?_⟩
  change |2 * inner ℝ (ι (γ 0)) v / ‖ι (γ 0)‖ ^ 2| ≤ 2 * m x
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos hn,
    div_le_iff₀ hn, hγ]
  calc
    _ ≤ 2 * (‖ι x‖ * ‖v‖) := mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm _ _) (by norm_num)
    _ ≤ 2 * (‖ι x‖ * (m x * ‖ι x‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

section Graph

/-- A point in this Euclidean space records both g and its inverse. -/
abbrev Pair (n : ℕ) := EuclideanSpace ℝ (Bool × Fin n × Fin n)

def graph (n : ℕ) : Set (Pair n) :=
  {g | ∀ i j, (∑ k, g (true,i,k) * g (false,k,j)) = if i = j then 1 else 0}

theorem closedGraph (n : ℕ) : IsClosed (graph n) := by
  simp only [graph, Set.setOf_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_eq _ continuous_const
  fun_prop

theorem identityGraph (n : ℕ) : Nonempty (graph n) := by
  let g : Pair n := WithLp.toLp 2 fun a => if a.2.1 = a.2.2 then (1:ℝ) else 0
  refine ⟨g,?_⟩
  intro i j
  change (∑ k, (if i = k then (1:ℝ) else 0) * (if k = j then 1 else 0)) = _
  simp

theorem graph_ne {n : ℕ} [NeZero n] (g : graph n) : g.val ≠ 0 := by
  intro h
  have t := g.property (0 : Fin n) 0
  simp [h] at t

variable {n : ℕ}
abbrev Block (n : ℕ) := Fin n → Fin n → ℝ
def energy (h : Block n) := ∑ i, ∑ j, (h i j)^2

/-- Submultiplicativity of the Frobenius norm squared. -/
theorem productCost (a b : Block n) :
    (∑ i, ∑ j, (∑ k, a i k * b k j)^2) ≤ energy a * energy b := by
  unfold energy
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have e : (∑ k, ∑ j, (b k j)^2) = ∑ j, ∑ k, (b k j)^2 :=
    Finset.sum_comm
  rw [e, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a i) (fun k => b k j)

def block (g : Pair n) (u : Bool) : Block n := fun i j => g (u,i,j)

theorem pairCost (g : Pair n) :
    ‖g‖ ^ 2 = energy (block g true) + energy (block g false) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, energy, block]

/-- The first and second blocks of v are H g and -g⁻¹ H. -/
def Velocity (g v : Pair n) (H : Block n) : Prop :=
  (∀ i j, block v true i j = ∑ k, H i k * block g true k j) ∧
  (∀ i j, block v false i j = -(∑ k, block g false i k * H k j))

theorem velocityBound {g v : Pair n} {H : Block n} (hv : Velocity g v H) :
    ‖v‖ ≤ Real.sqrt (energy H) * ‖g‖ := by
  have hh : 0 ≤ energy H :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖v‖^2 ≤ (Real.sqrt (energy H) * ‖g‖)^2 := by
    rw [pairCost, mul_pow, Real.sq_sqrt hh, pairCost, mul_add, mul_comm (energy H) (energy (block g false))]
    apply add_le_add
    · unfold energy
      simp only [hv.1]
      exact productCost H (block g true)
    · unfold energy
      simp only [hv.2, neg_sq]
      exact productCost (block g false) H
  exact le_of_sq_le_sq h (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Approximate balancing on the graph of matrix inversion. The remaining
hypotheses concern the potential and its first variation along the indicated
curve. Compactness and the penalty derivative are proved internally. -/
theorem matrixBalance [NeZero n] (F : graph n → ℝ) (H : graph n → Block n)
    (hF : Continuous F) (lb : ∃ C, ∀ x, C ≤ F x)
    (variation : ∀ x, ∃ (γ : ℝ → graph n) (v : Pair n), γ 0 = x ∧
      HasDerivAt (fun t => F (γ t)) (energy (H x)) 0 ∧
      HasDerivAt (fun t => (γ t).val) v 0 ∧ Velocity x.val v (H x))
    {η : ℝ} (hη : 0 < η) :
    ∃ x, Real.sqrt (energy (H x)) ≤ 2*η := by
  letI := identityGraph n
  refine logBalance F (fun x => Real.sqrt (energy (H x))) hF lb Subtype.val
    (closedGraph n).isClosedEmbedding_subtypeVal graph_ne ?_ hη
  intro x
  obtain ⟨γ,v,hγ,hf,ht,hv⟩ := variation x
  refine ⟨γ,v,hγ,?_,ht,velocityBound hv⟩
  have hh : 0 ≤ energy (H x) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt hh]
  exact hf


open Filter Topology
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def tangent (A B H U : Mat n) : Pair n :=
  WithLp.toLp 2 fun i =>
    if i.1 then (H * A) i.2.1 i.2.2 else (-(B * H * U)) i.2.1 i.2.2

theorem continuous_tangent (A B H : Mat n) : Continuous (tangent A B H) := by
  unfold tangent
  refine (PiLp.continuous_toLp 2 (fun _ : Bool × Fin n × Fin n => ℝ)).comp ?_
  apply continuous_pi
  rintro ⟨b,i,j⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem curve (x : graph n) (H : Block n) :
    ∃ (γ : ℝ → graph n) (v : Pair n), γ 0 = x ∧
      HasDerivAt (fun t => (γ t).val) v 0 ∧ Velocity x.val v H ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Matrix.of (block (γ t).val true) =
        (1 + t • Matrix.of H) * Matrix.of (block x.val true) := by
  classical
  let A := Matrix.of (block x.val true)
  let B := Matrix.of (block x.val false)
  let K := Matrix.of H
  have hab : A * B = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact x.property i j
  let M : ℝ → Mat n := fun t => 1 + t • K
  have cm : Continuous M := continuous_const.add (continuous_id.smul continuous_const)
  have m0 : M 0 = 1 := by simp [M]
  have ci : ContinuousAt Inv.inv (M 0) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv', m0, Matrix.det_one]
    exact continuousAt_inv₀ one_ne_zero
  let V : ℝ → Pair n := fun t => tangent A B K (M t)⁻¹
  have cv : ContinuousAt V 0 :=
    (continuous_tangent A B K).continuousAt.comp (ci.comp cm.continuousAt)
  let G : ℝ → Pair n := fun t => x.val + t • V t
  have first (t : ℝ) : Matrix.of (block (G t) true) = M t * A := by
    unfold M
    rw [add_mul, one_mul, smul_mul_assoc]
    rfl
  have mem : ∀ᶠ t in 𝓝 (0:ℝ), G t ∈ graph n := by
    have hd : (M 0).det ≠ 0 := by simp [m0]
    filter_upwards [cm.matrix_det.continuousAt.eventually_ne hd] with t h
    have hu := Matrix.mul_nonsing_inv (M t) (isUnit_iff_ne_zero.mpr h)
    have back : Matrix.of (block (G t) false) = B * (M t)⁻¹ := by
      change B + t • (-(B * K * (M t)⁻¹)) = _
      rw [smul_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      have e := congrArg (fun z => B * z) hu
      change B * ((1 + t • K) * (M t)⁻¹) = B * 1 at e
      rw [add_mul, one_mul, smul_mul_assoc, mul_add, mul_smul_comm, ← mul_assoc, mul_one] at e
      exact e.symm
    have inv : Matrix.of (block (G t) true) * Matrix.of (block (G t) false) = 1 := by
      rw [first, back, ← mul_assoc, mul_assoc (M t) A B, hab, mul_one, hu]
    intro i j
    have e := congrArg (fun z : Mat n => z i j) inv
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, block] using e
  let γ : ℝ → graph n := fun t => if ht : G t ∈ graph n then ⟨G t,ht⟩ else x
  have eg : ∀ᶠ t in 𝓝 (0:ℝ), (γ t).val = G t := by
    filter_upwards [mem] with t ht
    simp [γ, ht]
  have z : γ 0 = x := by
    apply Subtype.ext
    rw [eg.self_of_nhds]
    simp [G]
  refine ⟨γ,V 0,z,?_,?_,?_⟩
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (cv.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [eg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ne
    change t ≠ 0 at ne
    simp only [zero_add, z, ht, G, add_sub_cancel_left, inv_smul_smul₀ ne]
  · have e : V 0 = tangent A B K 1 := by simp [V, m0]
    rw [e]
    constructor
    · intro i j
      exact Matrix.mul_apply (M := K) (N := A) (i := i) (k := j)
    · intro i j
      change (-(B * K * (1 : Mat n))) i j = _
      rw [mul_one, Matrix.neg_apply]
      exact congrArg Neg.neg (Matrix.mul_apply (M := B) (N := K) (i := i) (k := j))
  · filter_upwards [eg] with t ht
    rw [ht]
    exact first t

end Graph
#print axioms balance
#print axioms logBalance
#print axioms matrixBalance
#print axioms curve
end
end Graviterra.MomentBalance

/-!
Real symmetric projections representing flag cuts. The trace pairing
dominates the pairing from intersection dimensions. For one nested
family the two quadratic forms are equal. Offsets may have either sign.
-/
namespace Graviterra.TraceCut
open Matrix
noncomputable section

abbrev Mat (n : Type*) := Matrix n n ℝ
variable {n : Type*} [Fintype n]

structure Projection (P : Mat n) : Prop where
  symm : Pᵀ = P
  idem : P * P = P

theorem gram_nonneg (A : Mat n) : 0 ≤ trace (Aᵀ * A) := by
  simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem reverse {P Q R : Mat n} (p : Projection P) (q : Projection Q)
    (r : Projection R) (e : P * Q = R) : Q * P = R := by
  have h := congrArg Matrix.transpose e
  rwa [transpose_mul, p.symm, q.symm, r.symm] at h

/-- R may be any orthogonal projection contained in the intersection.
The identity behind the bound is ‖PQ − R‖² = tr(PQ) − tr(R). -/
theorem overlap {P Q R : Mat n} (p : Projection P) (q : Projection Q)
    (r : Projection R) (hp : P * R = R) (hq : Q * R = R) :
    trace R ≤ trace (P * Q) := by
  have a : Q * P * (P * Q) = Q * P * Q := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Q P P, p.idem]
  have b : Q * P * R = R := by rw [Matrix.mul_assoc, hp, hq]
  have c : R * (P * Q) = R := by
    rw [← Matrix.mul_assoc, reverse p r r hp, reverse q r r hq]
  have z := gram_nonneg (P * Q - R)
  rw [transpose_sub, transpose_mul, p.symm, q.symm, r.symm,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, a, b, c, r.idem,
      sub_self, sub_zero, trace_sub, trace_mul_cycle, q.idem, trace_mul_comm] at z
  exact sub_nonneg.mp z

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def jumps (x : ι → ℝ) (P : ι → Mat n) : Mat n := ∑ i, x i • P i

theorem jumps_trace (x : ι → ℝ) (P : ι → Mat n) :
    trace (jumps x P) = ∑ i, x i * trace (P i) := by
  simp only [jumps, trace_sum, trace_smul, smul_eq_mul]

theorem jumps_pair (x : ι → ℝ) (y : κ → ℝ) (P : ι → Mat n) (Q : κ → Mat n) :
    trace (jumps x P * jumps y Q) =
      ∑ i, ∑ j, x i * (y j * trace (P i * Q j)) := by
  unfold jumps
  rw [Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_sum, trace_sum, Finset.mul_sum]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul]

variable [DecidableEq n]

def spectral (c : ℝ) (x : ι → ℝ) (P : ι → Mat n) : Mat n :=
  c • (1 : Mat n) + jumps x P

theorem symmetric (c : ℝ) (x : ι → ℝ) (P : ι → Mat n)
    (p : ∀ i, Projection (P i)) : (spectral c x P)ᵀ = spectral c x P := by
  simp only [spectral, jumps, transpose_add, transpose_sum, transpose_smul, transpose_one,
    fun i => (p i).symm]

/-- Expansion of the unnormalized flag pairing. The last argument
supplies intersection projections for the two cut families. -/
def pairing (c d : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (P : ι → Mat n) (Q : κ → Mat n) (R : ι → κ → Mat n) : ℝ :=
  c * (d * Fintype.card n) + c * trace (jumps y Q) +
    (d * trace (jumps x P) + ∑ i, ∑ j, x i * (y j * trace (R i j)))

theorem expand (c d : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (P : ι → Mat n) (Q : κ → Mat n) :
    trace (spectral c x P * spectral d y Q) =
    pairing c d x y P Q (fun i j => P i * Q j) := by
  unfold spectral pairing
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, trace_add, trace_add, trace_add, jumps_pair]
  simp only [trace_smul, smul_eq_mul, trace_one]

theorem dominates (c d : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (P : ι → Mat n) (Q : κ → Mat n) (R : ι → κ → Mat n)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (p : ∀ i, Projection (P i)) (q : ∀ j, Projection (Q j))
    (r : ∀ i j, Projection (R i j))
    (hp : ∀ i j, P i * R i j = R i j) (hq : ∀ i j, Q j * R i j = R i j) :
    pairing c d x y P Q R ≤ trace (spectral c x P * spectral d y Q) := by
  rw [expand]
  unfold pairing
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (overlap (p i) (q j) (r i j) (hp i j) (hq i j)) (hy j))
    (hx i)

theorem norm [LinearOrder ι] (c : ℝ) (x : ι → ℝ) (P : ι → Mat n)
    (p : ∀ i, Projection (P i)) (nested : ∀ i j, i ≤ j → P j * P i = P i) :
    trace (spectral c x P * spectral c x P) =
    pairing c c x x P P (fun i j => P (min i j)) := by
  have e : (fun i j => P i * P j) = fun i j => P (min i j) := by
    funext i j
    rcases le_total i j with h | h
    · rw [min_eq_left h]
      exact reverse (p j) (p i) (p i) (nested i j h)
    · rw [min_eq_right h]
      exact nested j i h
  rw [expand, e]

theorem contractive [LinearOrder ι] [LinearOrder κ]
    (c d : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (P : ι → Mat n) (Q : κ → Mat n) (R : ι → κ → Mat n)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (p : ∀ i, Projection (P i)) (q : ∀ j, Projection (Q j))
    (r : ∀ i j, Projection (R i j))
    (np : ∀ i j, i ≤ j → P j * P i = P i)
    (nq : ∀ i j, i ≤ j → Q j * Q i = Q i)
    (hp : ∀ i j, P i * R i j = R i j) (hq : ∀ i j, Q j * R i j = R i j) :
    trace ((spectral c x P - spectral d y Q)ᵀ * (spectral c x P - spectral d y Q)) ≤
      pairing c c x x P P (fun i j => P (min i j)) +
      pairing d d y y Q Q (fun i j => Q (min i j)) - 2 * pairing c d x y P Q R := by
  rw [transpose_sub, symmetric c x P p, symmetric d y Q q,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      trace_mul_comm (spectral d y Q) (spectral c x P),
      norm c x P p np, norm d y Q q nq]
  linarith [dominates c d x y P Q R hx hy p q r hp hq]

#print axioms contractive

#print axioms overlap
#print axioms jumps_trace
#print axioms symmetric
#print axioms dominates
#print axioms norm
end
end Graviterra.TraceCut

namespace Graviterra.TraceCut
noncomputable section
open Matrix Module
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : Type*} [Fintype n] [DecidableEq n] (b : OrthonormalBasis n ℝ V)

/-- Coordinate matrix of the actual orthogonal projection for a subspace. -/
def proj (U : Submodule ℝ V) : Mat n :=
  LinearMap.toMatrix b.toBasis b.toBasis (U.starProjection : V →ₗ[ℝ] V)

theorem proj_nested {U W : Submodule ℝ V} (h : U ≤ W) :
    proj b W * proj b U = proj b U := by
  unfold proj
  rw [← LinearMap.toMatrix_comp]
  apply congrArg (LinearMap.toMatrix b.toBasis b.toBasis)
  ext v
  exact Submodule.starProjection_eq_self_iff.mpr (h (U.starProjection_apply_mem v))

theorem proj_laws (U : Submodule ℝ V) : Projection (proj b U) := by
  refine ⟨?_, proj_nested b le_rfl⟩
  ext i j
  simp only [proj, transpose_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
    b.coe_toBasis, b.repr_apply_apply, ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, U.inner_starProjection_left_eq_right]

theorem proj_trace (U : Submodule ℝ V) : trace (proj b U) = (finrank ℝ U : ℝ) := by
  have e : LinearMap.IsProj U (U.starProjection : V →ₗ[ℝ] V) :=
    ⟨U.starProjection_apply_mem, fun _ h => Submodule.starProjection_eq_self_iff.mpr h⟩
  unfold proj
  rw [← LinearMap.trace_eq_matrix_trace]
  exact e.trace

theorem meet_le (U W : Submodule ℝ V) :
    (finrank ℝ ↥(U ⊓ W) : ℝ) ≤ trace (proj b U * proj b W) := by
  rw [← proj_trace b (U ⊓ W)]
  exact overlap (proj_laws b U) (proj_laws b W) (proj_laws b (U ⊓ W))
    (proj_nested b inf_le_left) (proj_nested b inf_le_right)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Unnormalized flag pairing directly in terms of intersection dimensions. -/
def joint (c d : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (U : ι → Submodule ℝ V) (W : κ → Submodule ℝ V) : ℝ :=
  c * (d * finrank ℝ V) + c * (∑ j, y j * finrank ℝ (W j)) +
    (d * (∑ i, x i * finrank ℝ (U i)) +
      ∑ i, ∑ j, x i * (y j * finrank ℝ ↥(U i ⊓ W j)))

def representative (c : ℝ) (x : ι → ℝ) (U : ι → Submodule ℝ V) : Mat n :=
  spectral c x (fun i => proj b (U i))

theorem joint_eq (c d : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (U : ι → Submodule ℝ V) (W : κ → Submodule ℝ V) :
    joint c d x y U W = pairing c d x y (fun i => proj b (U i)) (fun j => proj b (W j))
      (fun i j => proj b (U i ⊓ W j)) := by
  simp only [joint, pairing, jumps_trace, proj_trace, finrank_eq_card_basis b.toBasis]

theorem joint_le (c d : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (U : ι → Submodule ℝ V) (W : κ → Submodule ℝ V)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    joint c d x y U W ≤ trace (representative b c x U * representative b d y W) := by
  rw [joint_eq b]
  exact dominates c d x y _ _ _ hx hy
    (fun _ => proj_laws b _) (fun _ => proj_laws b _) (fun _ _ => proj_laws b _)
    (fun _ _ => proj_nested b inf_le_left) (fun _ _ => proj_nested b inf_le_right)

theorem joint_self [LinearOrder ι] (c : ℝ) (x : ι → ℝ)
    (U : ι → Submodule ℝ V) (hu : Monotone U) :
    trace (representative b c x U * representative b c x U) = joint c c x x U U := by
  have e : (fun i j => proj b (U i ⊓ U j)) = fun i j => proj b (U (min i j)) := by
    funext i j
    rcases le_total i j with h | h
    · rw [min_eq_left h, inf_of_le_left (hu h)]
    · rw [min_eq_right h, inf_of_le_right (hu h)]
  rw [joint_eq b, e]
  exact norm c x _ (fun _ => proj_laws b _) (fun _ _ h => proj_nested b (hu h))

theorem joint_contractive [LinearOrder ι] [LinearOrder κ]
    (c d : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (U : ι → Submodule ℝ V) (W : κ → Submodule ℝ V)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hu : Monotone U) (hw : Monotone W) :
    trace ((representative b c x U - representative b d y W)ᵀ *
      (representative b c x U - representative b d y W)) ≤
      joint c c x x U U + joint d d y y W W - 2 * joint c d x y U W := by
  have su : (representative b c x U)ᵀ = representative b c x U :=
    symmetric c x _ (fun _ => proj_laws b _)
  have sw : (representative b d y W)ᵀ = representative b d y W :=
    symmetric d y _ (fun _ => proj_laws b _)
  rw [transpose_sub, su, sw, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub,
    trace_sub, trace_sub, trace_mul_comm (representative b d y W) (representative b c x U),
    joint_self b c x U hu, joint_self b d y W hw]
  linarith [joint_le b c d x y U W hx hy]

#print axioms meet_le
#print axioms joint_le
#print axioms joint_self
#print axioms joint_contractive
end
end Graviterra.TraceCut
namespace Graviterra.FanoGap
noncomputable section
abbrev Row := Fin 7 → ℝ
def mean (p : Row) := (∑ i, p i) / 7
def dot (p q : Row) := (∑ i, p i * q i) / 7
def energy (p : Row) := dot p p
def variance (p : Row) := energy p - mean p ^ 2

/-- The three points on line i. These same triples of line indices
are frames in the dual plane. -/
def inc (p : Row) : Row := fun i => p i + p (i+1) + p (i+3)
def Design (L : Row → Row) : Prop :=
  ∀ p, mean (L p) = 3 * mean p ∧ variance (L p) = 2 * variance p

theorem seven (f : Row) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

set_option maxHeartbeats 1400000 in
theorem incDesign : Design inc := by
  intro p
  have m : mean (inc p) = 3 * mean p := by
    simp only [mean, inc, seven,
      show (0 : Fin 7) + 1 = 1 from rfl,
      show (0 : Fin 7) + 3 = 3 from rfl,
      show (1 : Fin 7) + 1 = 2 from rfl,
      show (1 : Fin 7) + 3 = 4 from rfl,
      show (2 : Fin 7) + 1 = 3 from rfl,
      show (2 : Fin 7) + 3 = 5 from rfl,
      show (3 : Fin 7) + 1 = 4 from rfl,
      show (3 : Fin 7) + 3 = 6 from rfl,
      show (4 : Fin 7) + 1 = 5 from rfl,
      show (4 : Fin 7) + 3 = 0 from rfl,
      show (5 : Fin 7) + 1 = 6 from rfl,
      show (5 : Fin 7) + 3 = 1 from rfl,
      show (6 : Fin 7) + 1 = 0 from rfl,
      show (6 : Fin 7) + 3 = 2 from rfl]
    ring!
  refine ⟨m,?_⟩
  unfold variance
  rw [m]
  simp only [energy,dot,mean,inc,seven,
      show (0 : Fin 7) + 1 = 1 from rfl,
      show (0 : Fin 7) + 3 = 3 from rfl,
      show (1 : Fin 7) + 1 = 2 from rfl,
      show (1 : Fin 7) + 3 = 4 from rfl,
      show (2 : Fin 7) + 1 = 3 from rfl,
      show (2 : Fin 7) + 3 = 5 from rfl,
      show (3 : Fin 7) + 1 = 4 from rfl,
      show (3 : Fin 7) + 3 = 6 from rfl,
      show (4 : Fin 7) + 1 = 5 from rfl,
      show (4 : Fin 7) + 3 = 0 from rfl,
      show (5 : Fin 7) + 1 = 6 from rfl,
      show (5 : Fin 7) + 3 = 1 from rfl,
      show (6 : Fin 7) + 1 = 0 from rfl,
      show (6 : Fin 7) + 3 = 2 from rfl]
  ring!

theorem covariance (p q : Row) (s : ℝ) :
    0 ≤ variance p + s^2 * variance q - 2*s*(dot p q - mean p * mean q) := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg ((p i - s*q i) - (mean p - s*mean q)))
  simp only [sub_sq, mul_pow, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  unfold variance energy dot
  have z : (∑ x, 2*p x*(s*q x)) = 2*s*(∑ i, p i*q i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [z] at h
  norm_num at h
  simp only [sq] at h ⊢
  unfold mean at *
  linarith

theorem incidence (p n : Row) :
    2 * dot (inc p) n + (3+816/577)*(mean p^2 + mean n^2) ≤
      3 * (mean p + mean n)^2 + 577/408*(energy p + energy n) := by
  have g := covariance (inc p) n (577/408)
  rw [(incDesign p).1,(incDesign p).2] at g
  unfold variance at g
  have h : 0 ≤ energy p := by
    unfold energy dot
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (by norm_num)
  linarith [sq_nonneg (mean n)]


/-- Absorb a small balance error without a compactness assumption. -/
theorem weighted (p n : Row) :
    2 * dot (inc p) n + 88284/10000 * mean p^2 ≤
    1000000 * (mean p + mean n)^2 + 577/408 * (energy p + energy n) := by
  linarith [incidence p n, sq_nonneg (mean p - 200000*(mean p+mean n)),
    sq_nonneg (mean p), sq_nonneg (mean p+mean n)]

abbrev Three := Fin 3 → ℝ
def cost (v : Three) :=
  ((v 0-v 1)^2 + (v 1-v 2)^2 + (v 2-v 0)^2)/3
def size (v : Three) := ((v 0)^2+(v 1)^2+(v 2)^2)/3
def align (x y z : ℝ) (v : Three) :=
  ((y+z)*v 0 + (z+x)*v 1 + (x+y)*v 2)/3

/-- A scalar sum-of-squares certificate on a single line.
The first square controls the means, the others the centered vectors. -/
theorem line (x y z : ℝ) (v : Three) :
    align x y z v ≤ (243/500)*size v + (43/10-243/500)/3*cost v +
      (500/243-5/86)*((x+y+z)/3)^2 + (5/86)*((x^2+y^2+z^2)/3) := by
  let u := (v 0+v 1+v 2)/3
  let m := (x+y+z)/3
  have a := sq_nonneg (243/500*u - m)
  have b := sq_nonneg (43/10*(v 0-u)+(x-m)/2)
  have c := sq_nonneg (43/10*(v 1-u)+(y-m)/2)
  have d := sq_nonneg (43/10*(v 2-u)+(z-m)/2)
  unfold u m at *
  unfold align size cost
  linarith

def link (p : Row) (v : Fin 7 → Three) : Row :=
  fun i => align (p i) (p (i+1)) (p (i+3)) (v i)

/-- Average over all seven lines before applying the incidence bound. -/
theorem lines (p : Row) (v : Fin 7 → Three) :
    mean (link p v) ≤ 243/500 * mean (size ∘ v) + (43/10-243/500)/3 * mean (cost ∘ v) +
      ((500/243-5/86)/9)*(2 * energy p + 7 * mean p^2) + 5/86 * energy p := by
  have f : energy (inc p) = 2 * energy p + 7 * mean p ^ 2 := by
    have g := (incDesign p).2
    unfold variance at g
    rw [(incDesign p).1] at g
    linarith
  have m : mean (inc fun i => p i ^ 2) = 3 * energy p := by
    rw [(incDesign _).1]
    simp [energy,dot,mean,sq]
  have e (i : Fin 7) : link p v i ≤
      243/500*(size ∘ v) i + (43/10-243/500)/3*(cost ∘ v) i +
      ((500/243-5/86)/9)*(inc p i * inc p i) + 5/258*inc (fun k => p k ^ 2) i := by
    simp only [link, inc, Function.comp_apply]
    linarith [line (p i) (p (i+1)) (p (i+3)) (v i)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [← f]
  unfold energy dot mean at *
  linarith

/-- The hypotheses are aggregates over coordinates of the ordinary
Euclidean representatives. v d i lists the three pair-total coordinates
on line i, ordered by omitted point. -/
theorem gap {κ : Type*} [Fintype κ]
    (p n : κ → Row) (v : κ → Fin 7 → Three)
    (pos : ∑ d, energy (p d) = 1) (neg : ∑ d, energy (n d) = 1)
    (pairs : ∑ d, mean (size ∘ v d) = 2)
    (overlap : 0 ≤ ∑ d, dot (inc (p d)) (n d))
    (alignment : 2 ≤ ∑ d, mean (link (p d) (v d)))
    (balance : ∑ d, (mean (p d) + mean (n d))^2 ≤ 1/10^12) :
    3/140 < ∑ d, mean (cost ∘ v d) := by
  have w := Finset.sum_le_sum (s := Finset.univ) (fun d _ => weighted (p d) (n d))
  have u := Finset.sum_le_sum (s := Finset.univ) (fun d _ => lines (p d) (v d))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at w u
  linarith


abbrev Coord (n : ℕ) := Fin n × Fin n

def residual {n : ℕ} (p q : Coord n → Row) : MomentBalance.Block n :=
  fun i j => mean (p (i,j)) + mean (q (i,j))

/-- One certificate for the finite obstruction. Input is a continuous,
bounded-below potential on the graph of inversion, its first variation,
and normalized coordinate data at every metric. No balancing input is
required. The comparison cost may be an upper bound on the average.
The construction of these inputs from flags is documented separately. -/
theorem finiteObstruction {n : ℕ} [NeZero n]
    (p q : MomentBalance.graph n → Coord n → Row)
    (v : MomentBalance.graph n → Coord n → Fin 7 → Three)
    (F : MomentBalance.graph n → ℝ)
    (hF : Continuous F) (lb : ∃ C, ∀ x, C ≤ F x)
    (variation : ∀ x, ∃ (γ : ℝ → MomentBalance.graph n) (u : MomentBalance.Pair n),
      γ 0 = x ∧ HasDerivAt (fun t => F (γ t))
        (MomentBalance.energy (residual (p x) (q x))) 0 ∧
      HasDerivAt (fun t => (γ t).val) u 0 ∧
      MomentBalance.Velocity x.val u (residual (p x) (q x)))
    (pos : ∀ x, ∑ d, energy (p x d) = 1)
    (neg : ∀ x, ∑ d, energy (q x d) = 1)
    (pairs : ∀ x, ∑ d, mean (size ∘ v x d) = 2)
    (overlap : ∀ x, 0 ≤ ∑ d, dot (inc (p x d)) (q x d))
    (alignment : ∀ x, 2 ≤ ∑ d, mean (link (p x d) (v x d)))
    {D : ℝ} (bound : ∀ x, ∑ d, mean (cost ∘ v x d) ≤ D) :
    3/140 < D := by
  obtain ⟨x,hx⟩ := MomentBalance.matrixBalance F (fun x => residual (p x) (q x))
    hF lb variation (η := 1/2000000) (by norm_num)
  have hp : 0 ≤ MomentBalance.energy (residual (p x) (q x)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine lt_of_lt_of_le (gap _ _ _ (pos x) (neg x) (pairs x) (overlap x) (alignment x) ?_)
    (bound x)
  rw [Fintype.sum_prod_type]
  change MomentBalance.energy (residual (p x) (q x)) ≤ 1/10^12
  nlinarith [Real.sq_sqrt hp,Real.sqrt_nonneg (MomentBalance.energy (residual (p x) (q x)))]

#print axioms incDesign
#print axioms incidence
#print axioms line
#print axioms lines
#print axioms gap
#print axioms finiteObstruction
end
end Graviterra.FanoGap

namespace Graviterra.SignedRank
open Matrix FanoGap TraceCut
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Weights include the factor 1/√(ambient dimension).
Order the upper cuts from smallest to largest subspace. -/
structure Flag (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  levels : ℕ
  offset : ℝ
  w : Fin levels → ℝ
  U : Fin levels → Submodule ℝ V
  hw : ∀ i, 0 ≤ w i
  hu : Monotone U

def pair (p q : Flag V) :=
  joint p.offset q.offset p.w q.w p.U q.U

def dist2 (p q : Flag V) := pair p p + pair q q - 2 * pair p q

variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)

def mat (p : Flag V) := representative b p.offset p.w p.U
def entry (p : Flag V) (d : Coord n) := mat b p d.1 d.2
def hpair (p q : Flag V) := ∑ d, entry b p d * entry b q d

theorem tracePair (p q : Flag V) :
    hpair b p q = trace (mat b p * mat b q) := by
  have h : (mat b q)ᵀ = mat b q :=
    TraceCut.symmetric _ _ _ (fun _ => proj_laws b _)
  unfold hpair entry
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← h]
  simp [trace,Matrix.mul_apply]

theorem compare (p q : Flag V) : pair p q ≤ hpair b p q := by
  rw [tracePair]
  exact joint_le b _ _ _ _ _ _ p.hw q.hw

theorem normPair (p : Flag V) : hpair b p p = pair p p := by
  rw [tracePair]
  exact joint_self b _ _ _ p.hu

theorem contract (p q : Flag V) :
    ∑ d, (entry b p d - entry b q d)^2 ≤ dist2 p q := by
  have z (s t : ℝ) : (s-t)^2 = s*s - 2*(s*t) + t*t := by ring
  simp only [z, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h := compare b p q
  have hp := normPair b p
  have hq := normPair b q
  unfold hpair at h hp hq
  unfold dist2
  linarith

abbrev Family (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Fin 7 → Flag V
abbrev Totals (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Fin 7 → Fin 3 → Flag V

def rows (p : Family V) (d : Coord n) : Row := fun i => entry b (p i) d
def values (v : Totals V) (d : Coord n) (i : Fin 7) : Three := fun k => entry b (v i k) d

theorem avg {κ : Type*} [Fintype κ] (f : κ → Row) :
    ∑ d, mean (f d) = mean (fun i => ∑ d, f d i) := by
  unfold mean
  rw [← Finset.sum_div, Finset.sum_comm]

theorem lower {u : Row} {a : ℝ} (h : ∀ i, a ≤ u i) : a ≤ mean u := by
  have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at k
  norm_num at k
  unfold mean
  linarith

theorem constMean {u : Row} {a : ℝ} (h : ∀ i, u i = a) : mean u = a := by
  simp [mean,h]

theorem pointNorm (p : Family V) (h : ∀ i, pair (p i) (p i) = 1) :
    ∑ d, energy (rows b p d) = 1 := by
  unfold energy dot
  rw [← Finset.sum_div, Finset.sum_comm]
  exact constMean (u := fun i => hpair b (p i) (p i)) (fun i => (normPair b _).trans (h i))

theorem pairNorm (v : Totals V) (h : ∀ i j, pair (v i j) (v i j) = 2) :
    ∑ d, mean (size ∘ values b v d) = 2 := by
  rw [avg (fun d => size ∘ values b v d)]
  apply constMean
  intro i
  have k (j) := (normPair b (v i j)).trans (h i j)
  unfold hpair at k
  simp only [Function.comp_apply,size,values,sq, ← Finset.sum_div,Finset.sum_add_distrib,k]
  norm_num

theorem admissible (p q : Family V)
    (h : ∀ i, 0 ≤ pair (p i) (q i) ∧ 0 ≤ pair (p (i+1)) (q i) ∧ 0 ≤ pair (p (i+3)) (q i)) :
    0 ≤ ∑ d, dot (inc (rows b p d)) (rows b q d) := by
  unfold dot
  rw [← Finset.sum_div,Finset.sum_comm]
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  simp only [inc,rows,add_mul,Finset.sum_add_distrib]
  exact add_nonneg (add_nonneg ((h i).1.trans (compare b _ _))
    ((h i).2.1.trans (compare b _ _))) ((h i).2.2.trans (compare b _ _))

def contained (p : Family V) (v : Totals V) : Prop :=
  ∀ i, 1 ≤ pair (p (i+1)) (v i 0) ∧ 1 ≤ pair (p (i+3)) (v i 0) ∧
    1 ≤ pair (p (i+3)) (v i 1) ∧ 1 ≤ pair (p i) (v i 1) ∧
    1 ≤ pair (p i) (v i 2) ∧ 1 ≤ pair (p (i+1)) (v i 2)

theorem alignBound (p : Family V) (v : Totals V) (h : contained p v) :
    2 ≤ ∑ d, mean (link (rows b p d) (values b v d)) := by
  rw [avg (fun d => link (rows b p d) (values b v d))]
  apply lower
  intro i
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h i
  have e (x y : Flag V) (he : 1 ≤ pair x y) : 1 ≤ ∑ d, entry b x d * entry b y d :=
    he.trans (compare b x y)
  simp only [link,align,rows,values,add_mul,← Finset.sum_div,Finset.sum_add_distrib]
  linarith [e _ _ h₁, e _ _ h₂, e _ _ h₃, e _ _ h₄, e _ _ h₅, e _ _ h₆]

def averageCost (v : Totals V) : ℝ := mean fun i =>
  (dist2 (v i 0) (v i 1) + dist2 (v i 1) (v i 2) + dist2 (v i 2) (v i 0))/3

theorem costBound (v : Totals V) :
    ∑ d, mean (cost ∘ values b v d) ≤ averageCost v := by
  rw [avg (fun d => cost ∘ values b v d)]
  unfold averageCost mean
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  simp only [Function.comp_apply,cost,values,← Finset.sum_div,Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add (contract b _ _) (contract b _ _)) (contract b _ _)) (by norm_num)

/-- Uniform obstruction for real subspace flags with the rank data
specified below. The potential and its directional variation are
explicit hypotheses. No Euclidean balance or trace inequalities are
assumed. All costs and inner products here use intersection dimensions. -/
theorem signedRankGap [NeZero n]
    (P N : MomentBalance.graph n → Family V)
    (W : MomentBalance.graph n → Totals V)
    (F : MomentBalance.graph n → ℝ)
    (continuous : Continuous F) (lb : ∃ C, ∀ x, C ≤ F x)
    (variation : ∀ x, ∃ (γ : ℝ → MomentBalance.graph n) (u : MomentBalance.Pair n),
      γ 0 = x ∧ HasDerivAt (fun t => F (γ t))
        (MomentBalance.energy (residual (rows b (P x)) (rows b (N x)))) 0 ∧
      HasDerivAt (fun t => (γ t).val) u 0 ∧
      MomentBalance.Velocity x.val u (residual (rows b (P x)) (rows b (N x))))
    (pos : ∀ x i, pair (P x i) (P x i) = 1)
    (neg : ∀ x i, pair (N x i) (N x i) = 1)
    (totals : ∀ x i j, pair (W x i j) (W x i j) = 2)
    (incident : ∀ x i, 0 ≤ pair (P x i) (N x i) ∧
      0 ≤ pair (P x (i+1)) (N x i) ∧ 0 ≤ pair (P x (i+3)) (N x i))
    (inside : ∀ x, contained (P x) (W x))
    {D : ℝ} (costs : ∀ x, averageCost (W x) ≤ D) : 3/140 < D :=
  finiteObstruction (fun x => rows b (P x)) (fun x => rows b (N x))
    (fun x => values b (W x)) F continuous lb variation
    (fun x => pointNorm b _ (pos x)) (fun x => pointNorm b _ (neg x))
    (fun x => pairNorm b _ (totals x))
    (fun x => admissible b _ _ (incident x)) (fun x => alignBound b _ _ (inside x))
    (fun x => (costBound b _).trans (costs x))

#print axioms contract
#print axioms pointNorm
#print axioms pairNorm
#print axioms admissible
#print axioms alignBound
#print axioms costBound
#print axioms signedRankGap
end
end Graviterra.SignedRank

namespace Graviterra.SignedRank
open FanoGap CommonMetric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ}

def first (x : MomentBalance.graph n) : Ambient n :=
  Matrix.of (MomentBalance.block x.val true)

theorem continuous_first : Continuous (first (n := n)) := by
  unfold first MomentBalance.block
  apply continuous_matrix
  intro i j
  simp only [Matrix.of_apply]
  fun_prop

theorem invertible (x : MomentBalance.graph n) : (first x).det ≠ 0 := by
  let B := Matrix.of (MomentBalance.block x.val false)
  have e : first x * B = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact x.property i j
  have h := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul (h ▸ one_ne_zero)

/-- Uniform gap using only algebraic and rank input. The complementary
cut bases and their orthonormal displays encode the opposite pairs.
The equation 'resolve' identifies the weighted projection sum with
the residual of the singleton flags at each change of coordinates. -/
theorem complementaryGap [NeZero n] (b : OrthonormalBasis (Fin n) ℝ V)
    (P N : MomentBalance.graph n → Family V)
    (W : MomentBalance.graph n → Totals V)
    {α : Type*} [Fintype α] (c : α → CutPair n)
    (bases : ∀ x i, Bases (c i) (first x))
    (resolve : ∀ x, ∑ i, contribution (bases x i) =
      Matrix.of (residual (rows b (P x)) (rows b (N x))))
    (pos : ∀ x i, pair (P x i) (P x i) = 1)
    (neg : ∀ x i, pair (N x i) (N x i) = 1)
    (totals : ∀ x i j, pair (W x i j) (W x i j) = 2)
    (incident : ∀ x i, 0 ≤ pair (P x i) (N x i) ∧
      0 ≤ pair (P x (i+1)) (N x i) ∧ 0 ≤ pair (P x (i+3)) (N x i))
    (inside : ∀ x, contained (P x) (W x))
    {D : ℝ} (costs : ∀ x, averageCost (W x) ≤ D) : 3/140 < D := by
  refine signedRankGap b P N W (fun x => total c (first x))
    (cont c first continuous_first invertible bases) (lowerBound c first invertible bases)
    ?_ pos neg totals incident inside costs
  intro x
  let H := residual (rows b (P x)) (rows b (N x))
  obtain ⟨γ,v,hz,hd,hv,he⟩ := MomentBalance.curve x H
  refine ⟨γ,v,hz,?_,hd,hv⟩
  have diff := totalDerivative c (first x) (Matrix.of H) (invertible x) (bases x) (resolve x)
  refine diff.congr_of_eventuallyEq ?_
  filter_upwards [he] with t ht
  exact congrArg (total c) ht

#print axioms complementaryGap
end
end Graviterra.SignedRank
