import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessProjection

/-! # An augmented diagonal profile survives the zero-weight specialization -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Polynomial

abbrev Depth (Ω : Type) [Fintype Ω] := Fin (Fintype.card Ω + 1)

variable {κ : Type} {A : Finset κ} {c : κ → ℝ} {v : κ → Ω → ℝ}

theorem freeze (h : ∀ n : Depth Ω, n.val ≠ 0 →
    ∑ i ∈ A, c i * B.reading S w n.val (v i) = 0)
    {q : ℝ[X]} (hq : q.natDegree ≤ Fintype.card Ω) :
    ∑ i ∈ A, c i * (v i ⬝ᵥ aeval (B.block S w) q *ᵥ v i) =
      q.eval 0 * ∑ i ∈ A, c i * (v i ⬝ᵥ v i) := by
  rw [aeval_eq_sum_range' (show q.natDegree < Fintype.card Ω + 1 by omega)]
  simp only [sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_zero,one_mulVec,coeff_zero_eq_eval_zero]
    ring
  intro n hn hn'
  have he := congrArg (q.coeff n * ·) (h ⟨n,Finset.mem_range.mp hn⟩ hn')
  simp only [Finset.mul_sum,mul_zero,reading] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  ring

def pin (S : Finset Ω) (a : Ω) := B.c a ^ 2 - (B.total S)⁻¹

def site (S : Finset Ω) (w : ι → ℝ) (n : Depth Ω) (i : Ω) :=
  if n.val = 0 then B.pin S i else B.reading S w n.val (B.point i)

theorem zero_row (hs : B.Joined S) (hw : ∀ i, 0 < w i)
    {c : Ω → ℝ} (h : ∀ n : Depth Ω, n.val ≠ 0 →
      ∑ i ∈ S, c i * B.reading S w n.val (B.point i) = 0) :
    ∑ i ∈ S, c i * B.pin S i = 0 := by
  obtain ⟨q,hq,hz,hk⟩ := kernel_polynomial (stiffness_selfadjoint B.vec (B.part S w))
  have he := B.freeze h hq
  apply (mul_eq_zero.mp (show q.eval 0 * (∑ i ∈ S, c i * B.pin S i) = 0 from ?_)).resolve_left hz
  conv_rhs => rw [← sub_self (q.eval 0 * ∑ i ∈ S, c i * (B.point i ⬝ᵥ B.point i))]
  conv_rhs => rhs; rw [← he]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [B.site_diag hs hw q hk hi,self,pin]
  ring

def Sites (S : Finset Ω) (w : ι → ℝ) (r : Ω → ℝ) : Prop :=
  ∀ c : Ω → ℝ, (∑ i ∈ S, c i * r i = 0) →
    (∀ n : Depth Ω, ∑ i ∈ S, c i * B.site S w n i = 0) → ∀ i ∈ S, c i = 0

theorem often_sites {r : Ω → ℝ} (h : B.Sites S w r) : Often fun z => B.Sites S z r := by
  let R (z : ι → ℝ) : Option (Depth Ω) → Ω → ℝ
    | none => r
    | some n => B.site S z n
  have p (n : Option (Depth Ω)) (i : Ω) :
      ∃ f : MvPolynomial ι ℝ, ∀ z, MvPolynomial.eval z f = R z n i := by
    cases n with
    | none => exact ⟨MvPolynomial.C (r i),fun _ => MvPolynomial.eval_C _⟩
    | some n =>
      by_cases hn : n.val = 0
      · exact ⟨MvPolynomial.C (B.pin S i),fun _ => by simp [R,site,hn]⟩
      · simpa only [R,site,if_neg hn] using B.read_poly S n.val (B.point i)
  obtain ⟨f,hf,hz⟩ := often_rank (w := w) S R p (fun c eq => h c (eq none) (fun n => eq (some n)))
  refine ⟨f,hf,fun z he c hc eq => hz z he c ?_⟩
  rintro (_|n)
  · exact hc
  · exact eq n

theorem Sites.positive {r c : Ω → ℝ} (s : B.Sites S w r) (hs : B.Joined S)
    (hw : ∀ i, 0 < w i) (hc : ∑ i ∈ S, c i * r i = 0)
    (eq : ∀ n : Depth Ω, n.val ≠ 0 →
      ∑ i ∈ S, c i * B.reading S w n.val (B.point i) = 0) : ∀ i ∈ S, c i = 0 := by
  apply s c hc
  intro n
  by_cases hn : n.val = 0
  · simpa only [site,if_pos hn] using B.zero_row hs hw eq
  · simpa only [site,if_neg hn] using eq n hn

assert_kernel_only freeze
assert_kernel_only pin
assert_kernel_only site
assert_kernel_only zero_row
assert_kernel_only Sites
assert_kernel_only often_sites
assert_kernel_only Sites.positive
end TetraStereo.Engine.RingSaddle.Passage.Network
end
