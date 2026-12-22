import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessPair

/-! # A kernel contraction kills the old columns exactly -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Polynomial

omit [Fintype Ω] in
theorem decompose (S : Finset Ω) (d : Ω) (f : ι → ℝ) :
    ∑ i ∈ B.edges (insert d S), f i = (∑ i ∈ B.fresh S d, f i) + ∑ i ∈ B.edges S, f i :=
  (Finset.sum_sdiff (B.edge_sub (Finset.subset_insert d S))).symm

theorem contract (hs : B.Joined S) (hw : ∀ i, 0 < w i) (hd : d ∉ S) {c : ι → ℝ}
    (eq : ∀ p, ∑ i ∈ B.edges (insert d S), c i * B.row S w p i = 0) :
    ∑ i ∈ B.fresh S d, c i = 0 := by
  obtain ⟨q,hq,hz,hk⟩ := kernel_polynomial (stiffness_selfadjoint B.vec (B.part S w))
  have e := B.freeze (S := S) (w := w) (v := B.vec) (A := B.edges (insert d S)) (c := c)
    (fun p _ => eq p) hq
  have f : ∑ i ∈ B.edges (insert d S), c i * (B.vec i ⬝ᵥ B.vec i) = 0 := by
    simpa only [row,reading,Fin.val_zero,pow_zero,one_mulVec] using eq 0
  have zero (i) (hi : i ∈ B.edges S) : B.vec i ⬝ᵥ aeval (B.block S w) q *ᵥ B.vec i = 0 := by
    have h := B.mem_edges.mp hi
    rw [show B.vec i ⬝ᵥ aeval (B.block S w) q *ᵥ B.vec i =
      (B.point (B.l i) - B.point (B.r i)) ⬝ᵥ aeval (B.block S w) q *ᵥ B.vec i from rfl,sub_dotProduct,
      sub_eq_zero]
    exact B.shape hs hw (hk _) h.1 h.2
  rw [f,mul_zero,B.decompose,Finset.sum_eq_zero (s := B.edges S)
    (fun i hi => by rw [zero i hi,mul_zero]),add_zero] at e
  have g : (∑ i ∈ B.fresh S d, c i) * (q.eval 0 * ((B.total S)⁻¹ + B.c d^2)) = 0 := by
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) e
    rw [B.fresh_eval hi,B.projected_edge hs hw q hk (B.corner hi).1 hd]
  have pos : 0 < B.c d := B.pos d
  have nn : 0 ≤ B.total S := Finset.sum_nonneg fun i _ => (B.mass_pos i).le
  exact (mul_eq_zero.mp g).resolve_right (mul_ne_zero hz (by positivity))

def lift (S : Finset Ω) (d : Ω) (c : ι → ℝ) (a : Ω) :=
  ∑ i ∈ B.fresh S d, if B.neighbor d i = a then c i else 0

omit [Fintype Ω] in
theorem lift_sum (S : Finset Ω) (d : Ω) (c : ι → ℝ) (f : Ω → ℝ) :
    ∑ a ∈ S, B.lift S d c a * f a = ∑ i ∈ B.fresh S d, c i * f (B.neighbor d i) := by
  simp only [lift,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [ite_mul,(B.corner hi).1]

omit [Fintype Ω] in
theorem lift_at {i : ι} (hi : i ∈ B.fresh S d) (c : ι → ℝ) :
    B.lift S d c (B.neighbor d i) = c i := by
  rw [lift,Finset.sum_eq_single_of_mem i hi,if_pos rfl]
  exact fun j hj ne => if_neg (fun h => ne (B.neighbor_unique hj hi h))

assert_kernel_only decompose
assert_kernel_only contract
assert_kernel_only lift
assert_kernel_only lift_sum
assert_kernel_only lift_at
end TetraStereo.Engine.RingSaddle.Passage.Network
end
