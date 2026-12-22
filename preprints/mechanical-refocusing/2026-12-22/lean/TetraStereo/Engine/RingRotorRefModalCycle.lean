import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalPivot

/-! # Explicit incidence tests for adding a vertex to a spring graph -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {κ : Type} {d : Fin n → ι → ℝ} {z x : Fin n → ι → ℝ} {μ : Fin n → ℝ}
    {c : ι → ℝ}
open Matrix
variable {R S : Type} [CommRing R] [CommRing S]
    {σ : Type} [Fintype σ] [DecidableEq σ] {u : ι → σ → ℝ} {w : ι → ℝ}
    {b : Fin n → σ → ℝ}
variable {a : Fin n → ι}
variable [Fintype κ] {v : κ → σ → ℝ}

variable [DecidableEq ι] {m : σ → ℝ} {x : σ} {p : Bool → σ}

def newStar (m : σ → ℝ) (x : σ) (p : κ → σ) (i : κ) : σ → ℝ :=
  Pi.single x (Real.sqrt (m x))⁻¹ - Pi.single (p i) (Real.sqrt (m (p i)))⁻¹

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype σ] in
theorem fresh_column (hu : ∀ i, u i x = 0) (hm : ∀ i, 0 < m i)
    {p : κ → σ} (hx : ∀ i, x ≠ p i) (i : κ) (c : Fin n → ℝ) :
    basisMatrix u a *ᵥ c ≠ newStar m x p i := by
  intro h
  have z := congrFun h x
  simp only [basisMatrix,mulVec,dotProduct,transpose_apply,of_apply,Function.comp_apply,hu,
    zero_mul,Finset.sum_const_zero,newStar,Pi.sub_apply,Pi.single_eq_same,
    Pi.single_eq_of_ne (hx i),sub_zero] at z
  exact (inv_ne_zero (Real.sqrt_pos.mpr (hm _)).ne') z.symm

/-- One new edge is always allowed when it exits the old span. -/
theorem Covers.one (s : Covers u a) (old : certificate n u ≠ 0) {r : σ → ℝ}
    (new : ∀ c, basisMatrix u a *ᵥ c ≠ r) :
    certificate (n+1) (Sum.elim u (fun _ : Unit => r)) ≠ 0 := by
  apply s.extend (w := fun _ => 0) old (fun _ => new)
  intro c hc i
  cases i
  have hz := hc ⟨0,by omega⟩
  simp only [Fintype.sum_unique,readings,pow_zero,one_mulVec] at hz
  exact (mul_eq_zero.mp hz).resolve_right (mt dotProduct_self_eq_zero.mp (off_space new))

/-- Two new edges suffice to close a cycle. The old graph can itself
have cycles. The pivot need only see exactly one of the two old sites. -/
theorem Covers.close_cycle (s : Covers u a) (hn : 0 < n) (old : certificate n u ≠ 0)
    (hm : ∀ i, 0 < m i) (hu : ∀ i, u i x = 0) (hx : ∀ i, x ≠ p i)
    (j : ι) (hj : u j (p true) ≠ 0) (hk : u j (p false) = 0) :
    certificate (n+1) (Sum.elim u (newStar m x p)) ≠ 0 := by
  apply s.two hn old (fresh_column hu hm hx) j
  · rw [newStar,dotProduct_sub,dotProduct_single,dotProduct_single,hu,zero_mul,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hj (inv_ne_zero (Real.sqrt_pos.mpr (hm _)).ne'))
  · rw [newStar,dotProduct_sub,dotProduct_single,dotProduct_single,hu,hk,zero_mul,zero_mul,sub_zero]

omit [Fintype σ] [DecidableEq σ] in
theorem tree_cover {r : Fin n → σ → ℝ} (h : LinearIndependent ℝ r) : Covers r id := by
  refine ⟨h,fun i => ⟨Pi.single i 1,?_⟩⟩
  rw [mulVec_single_one]
  rfl

variable {b d : Fin n → σ}

/-- In particular one may start with any leaf-ordered forest away from
the new site. This includes a path of at least two edges with its two
ends joined via a new vertex. All positive masses are allowed. -/
theorem LeafOrder.close_cycle (s : LeafOrder b d) (hn : 0 < n)
    (hm : ∀ i, 0 < m i) (hu : ∀ i, x ≠ b i ∧ x ≠ d i) (hx : ∀ i, x ≠ p i)
    (j : Fin n) (hj : p true = b j) (hk : p false ≠ b j ∧ p false ≠ d j) :
    certificate (n+1) (Sum.elim (incidence b d m) (newStar m x p)) ≠ 0 := by
  have i := s.independent hm
  apply (tree_cover i).close_cycle hn (independent_generic i).2.1 hm _ hx j
  · simp [incidence,hj,s.distinct j,(Real.sqrt_pos.mpr (hm (b j))).ne']
  · simp [incidence,hk.1,hk.2]
  · intro e
    simp [incidence,(hu e).1,(hu e).2]

assert_kernel_only fresh_column
assert_kernel_only Covers.one
assert_kernel_only Covers.close_cycle
assert_kernel_only tree_cover
assert_kernel_only LeafOrder.close_cycle
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
