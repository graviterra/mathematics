import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessDetector

/-! # Site and edge readings of the translation projector -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Polynomial

def mass (v : Ω) : ℝ := (B.c v ^ 2)⁻¹

def total (S : Finset Ω) : ℝ := ∑ a ∈ S, B.mass a

def travel (S : Finset Ω) : Ω → ℝ := ∑ a ∈ S, B.mass a • B.point a

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] [DecidableEq Ω] in
theorem mass_pos (v : Ω) : 0 < B.mass v := inv_pos.mpr (pow_pos (B.pos v) _)

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] [DecidableEq Ω] in
theorem total_pos (h : S.Nonempty) : 0 < B.total S :=
  Finset.sum_pos (fun i _ => B.mass_pos i) h

omit [Fintype ι] [DecidableEq ι] in
theorem self (i : Ω) : B.point i ⬝ᵥ B.point i = B.c i ^ 2 := by
  rw [dot_point]
  simp [point,sq]

omit [Fintype ι] [DecidableEq ι] in
theorem distinct {i j : Ω} (h : i ≠ j) : B.point i ⬝ᵥ B.point j = 0 := by
  rw [dot_point]
  simp [point,h]

omit [Fintype ι] [DecidableEq ι] in
theorem read_travel (ha : a ∈ S) : B.point a ⬝ᵥ B.travel S = 1 := by
  rw [travel,dotProduct_sum,Finset.sum_eq_single_of_mem a ha,dotProduct_smul,self,smul_eq_mul]
  · exact inv_mul_cancel₀ (pow_ne_zero _ (B.pos _).ne')
  intro i _ hi
  rw [dotProduct_smul,distinct B hi.symm,smul_zero]

theorem drift (S : Finset Ω) (w : ι → ℝ) : B.block S w *ᵥ B.travel S = 0 := by
  apply B.null
  intro i hi
  obtain ⟨l,r⟩ := B.mem_edges.mp hi
  rw [vec,sub_dotProduct,B.read_travel l,B.read_travel r,sub_self]

theorem shape (hs : B.Joined S) (hw : ∀ i, 0 < w i)
    {x : Ω → ℝ} (hz : B.block S w *ᵥ x = 0) (ha : a ∈ S) (hb : b ∈ S) :
    B.point a ⬝ᵥ x = B.point b ⬝ᵥ x := by
  have e : ∑ i ∈ B.edges S, w i * (B.vec i ⬝ᵥ x)^2 = 0 := by
    refine Eq.trans (b := x ⬝ᵥ B.block S w *ᵥ x) ?_ (by rw [hz,dotProduct_zero])
    rw [block_apply,dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul,dotProduct_comm x,smul_eq_mul]
    ring
  refine hs (fun v => B.point v ⬝ᵥ x) ?_ a ha b hb
  intro i hi
  have e' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hw i).le (sq_nonneg _))).mp e i hi
  have z := sq_eq_zero_iff.mp ((mul_eq_zero.mp e').resolve_left (hw i).ne')
  rwa [vec,sub_dotProduct,sub_eq_zero] at z

theorem site_diag (hs : B.Joined S) (hw : ∀ i, 0 < w i)
    (q : ℝ[X]) (hq : ∀ x, B.block S w *ᵥ (aeval (B.block S w) q *ᵥ x) = 0)
    (ha : a ∈ S) :
    B.point a ⬝ᵥ aeval (B.block S w) q *ᵥ B.point a =
      q.eval 0 * (B.total S)⁻¹ := by
  rw [← div_eq_mul_inv,eq_div_iff (B.total_pos ⟨a,ha⟩).ne',mul_comm]
  calc
    _ = B.travel S ⬝ᵥ aeval (B.block S w) q *ᵥ B.point a := by
      rw [travel,total,sum_dotProduct,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by
        rw [smul_dotProduct,smul_eq_mul,B.shape hs hw (hq _) hi ha]
    _ = _ := by
      rw [B.sym_eval,residual q _ (B.drift _ _),dotProduct_smul,B.read_travel ha,smul_eq_mul,mul_one]

theorem projected_edge (hs : B.Joined S) (hw : ∀ i, 0 < w i)
    (q : ℝ[X]) (hq : ∀ x, B.block S w *ᵥ (aeval (B.block S w) q *ᵥ x) = 0)
    (ha : a ∈ S) (hd : d ∉ S) :
    (B.point a - B.point d) ⬝ᵥ aeval (B.block S w) q *ᵥ (B.point a - B.point d) =
      q.eval 0 * ((B.total S)⁻¹ + B.c d ^ 2) := by
  have h : d ≠ a := fun e => hd (e.symm ▸ ha)
  rw [sub_dotProduct,mulVec_sub,dotProduct_sub,dotProduct_sub,
    B.site_diag hs hw q hq ha,B.sym_eval _ _ q (B.point d) (B.point a),
    residual _ _ (B.off hd),dotProduct_smul,dotProduct_smul,B.distinct h.symm,B.self,
    smul_eq_mul,smul_eq_mul]
  ring

assert_kernel_only mass
assert_kernel_only total
assert_kernel_only travel
assert_kernel_only mass_pos
assert_kernel_only total_pos
assert_kernel_only self
assert_kernel_only distinct
assert_kernel_only read_travel
assert_kernel_only drift
assert_kernel_only shape
assert_kernel_only site_diag
assert_kernel_only projected_edge
end TetraStereo.Engine.RingSaddle.Passage.Network
end
