import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityPlace

/-! # Extracting the alternating subsequence that forces exactly the placed degree -/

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

theorem select (w : ℝ → ℝ) (a : ℝ) (s : List ℝ) (ord : (a::s).Pairwise (· < ·))
    (nz : ∀ x ∈ a::s, w x ≠ 0) :
    0 < (-1:ℝ)^(degree w a s) * w a ∧
    ∃ f : ℕ → ℝ, StrictMono f ∧ a ≤ f 0 ∧ ∀ i < degree w a s,
      f i ∈ a::s ∧ (-1:ℝ)^(degree w a s-1-i) * w (f i) < 0 := by
  induction s generalizing a with
  | nil =>
    have st : StrictMono (fun i : ℕ => a+(i:ℝ)) :=
      strictMono_nat_of_lt_succ (fun i => by push_cast; linarith)
    rw [degree]
    split
    · rename_i p
      exact ⟨by simpa using p,_,st,by simp,by simp⟩
    · rename_i p
      have neg := lt_of_le_of_ne (not_lt.mp p) (nz a (by simp))
      refine ⟨by simpa using neg,_,st,by simp,?_⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simp [neg]
  | cons b s ih =>
    obtain ⟨sign,f,hf,hb,alt⟩ := ih b (List.pairwise_cons.mp ord).2
      (fun x hx => nz x (List.mem_cons_of_mem _ hx))
    have ab := (List.pairwise_cons.mp ord).1 b (by simp)
    have pos : 0 < w b ^ 2 := sq_pos_of_ne_zero (nz b (by simp))
    rw [degree]
    split
    · rename_i p
      refine ⟨?_,f,hf,ab.le.trans hb,fun i hi =>
        ⟨List.mem_cons_of_mem _ (alt i hi).1,(alt i hi).2⟩⟩
      apply pos_of_mul_pos_right _ pos.le
      convert mul_pos sign p using 1
      ring
    · rename_i p
      have neg := lt_of_le_of_ne (not_lt.mp p)
        (mul_ne_zero (nz a (by simp)) (nz b (by simp)))
      have neg' : (-1:ℝ)^degree w b s * w a < 0 := by
        apply neg_of_mul_neg_right _ pos.le
        convert mul_neg_of_pos_of_neg sign neg using 1
        ring
      let g : ℕ → ℝ := fun i => Nat.casesOn i a f
      have hg : StrictMono g := by
        apply strictMono_nat_of_lt_succ
        rintro (_|i)
        · exact ab.trans_le hb
        exact hf (Nat.lt_succ_self i)
      refine ⟨?_,g,hg,le_rfl,?_⟩
      · rw [pow_succ]
        linarith
      rintro (_|i) hi
      · exact ⟨List.mem_cons_self,by simpa [g] using neg'⟩
      obtain ⟨h₁,h₂⟩ := alt i (by omega)
      rw [show degree w b s+1-1-(i+1) = degree w b s-1-i by omega]
      exact ⟨List.mem_cons_of_mem _ h₁,h₂⟩

theorem minimum (w : ℝ → ℝ) (a : ℝ) (s : List ℝ) (ord : (a::s).Pairwise (· < ·))
    (nz : ∀ x ∈ a::s, w x ≠ 0) (t : List ℝ) (test : ∀ x ∈ a::s, 0 ≤ w x * signed x t) :
    degree w a s ≤ t.length := by
  obtain ⟨_,f,hf,_,alt⟩ := select w a s ord nz
  by_cases h : degree w a s = 0
  · omega
  have z := Transport.obstruction hf w t (degree w a s-1)
    (fun i hi => (alt i (by omega)).2) (fun i hi => test _ (alt i (by omega)).1)
  omega

end Signs

assert_kernel_only Signs.select
assert_kernel_only Signs.minimum
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
