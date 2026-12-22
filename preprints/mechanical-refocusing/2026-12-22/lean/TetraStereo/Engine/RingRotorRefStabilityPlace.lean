import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportOrientation

/-! # Root placement on the ordered nonzero signed nodes -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

namespace Signs
variable {w : ℝ → ℝ} {a b : ℝ} {s : List ℝ}

/-- Count adjacent changes, adding one exactly when the final weight is negative.
The empty list is handled separately. -/
def degree (w : ℝ → ℝ) (a : ℝ) : List ℝ → ℕ
  | [] => if 0 < w a then 0 else 1
  | b::s => if 0 < w a * w b then degree w b s else degree w b s + 1

theorem place (w : ℝ → ℝ) (a : ℝ) (s : List ℝ) (ord : (a::s).Pairwise (· < ·))
    (nz : ∀ x ∈ a::s, w x ≠ 0) :
    ∃ t : List ℝ, t.length = degree w a s ∧ (∀ x ≤ a, 0 < w a * signed x t) ∧
      ∀ x ∈ a::s, 0 < w x * signed x t := by
  induction s generalizing a with
  | nil =>
    rw [degree]
    split
    · rename_i p
      exact ⟨[],rfl,by simp [signed,p],by simp [signed,p]⟩
    · rename_i p
      have neg := lt_of_le_of_ne (not_lt.mp p) (nz a (by simp))
      have h : ∀ x ≤ a, 0 < w a * signed x [a+1] := by
        intro x hx
        simpa only [signed,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
          mul_pos_of_neg_of_neg neg (by linarith : x - (a+1) < 0)
      exact ⟨[a+1],rfl,h,by simpa using h a le_rfl⟩
  | cons b s ih =>
    obtain ⟨t,ht,lower,all⟩ := ih b (List.pairwise_cons.mp ord).2
      (fun x hx => nz x (List.mem_cons_of_mem _ hx))
    have left := (List.pairwise_cons.mp ord).1
    have ab := left b (by simp)
    have pos : 0 < w b ^ 2 := sq_pos_of_ne_zero (nz b (by simp))
    rw [degree]
    split
    · rename_i p
      have h (x : ℝ) (hx : x ≤ a) : 0 < w a * signed x t := by
        apply pos_of_mul_pos_right _ pos.le
        convert mul_pos p (lower x (hx.trans ab.le)) using 1
        ring
      refine ⟨t,ht,h,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h x le_rfl
      exact all x hx
    · rename_i p
      have neg := lt_of_le_of_ne (not_lt.mp p)
        (mul_ne_zero (nz a (by simp)) (nz b (by simp)))
      let c := (a+b)/2
      have h (x : ℝ) (hx : x ≤ a) : 0 < w a * signed x (c::t) := by
        have hc : x-c < 0 := by unfold c; linarith
        apply pos_of_mul_pos_right _ pos.le
        rw [show signed x (c::t) = (x-c)*signed x t by simp [signed]]
        convert mul_pos (mul_pos_of_neg_of_neg neg hc) (lower x (hx.trans ab.le)) using 1
        ring
      refine ⟨c::t,by simp [ht],h,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h x le_rfl
      have bx : b ≤ x := by
        rcases List.mem_cons.mp hx with rfl|hx
        · exact le_rfl
        exact ((List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 x hx).le
      rw [show signed x (c::t) = (x-c)*signed x t by simp [signed],mul_left_comm]
      exact mul_pos (by unfold c; linarith) (all x hx)

end Signs

assert_kernel_only Signs.place
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
