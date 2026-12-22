import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityAlternate

/-! # The least degree after sorting arbitrary support and deleting all zero differences -/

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

def reduced (S : Finset ℝ) (w : ℝ → ℝ) := (S.filter fun x => w x ≠ 0).sort

def threshold (S : Finset ℝ) (w : ℝ → ℝ) :=
  match reduced S w with
  | [] => 0
  | a::s => degree w a s

theorem pad (S : Finset ℝ) (w : ℝ → ℝ) (t : List ℝ) (p : ∀ x ∈ S, 0 ≤ w x * signed x t)
    (n : ℕ) (hn : t.length ≤ n) :
    ∃ l : List ℝ, l.length = n ∧ ∀ x ∈ S, 0 ≤ w x * signed x l := by
  obtain ⟨a,h⟩ := S.finite_toSet.bddBelow
  refine ⟨t ++ List.replicate (n-t.length) a,by simp; omega,?_⟩
  intro x hx
  have ha : 0 ≤ x-a := sub_nonneg.mpr (h hx)
  simpa [signed,mul_assoc] using mul_nonneg (p x hx) (pow_nonneg ha (n-t.length))

theorem exact_degree (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ) :
    (∃ t : List ℝ, t.length = n ∧ ∀ x ∈ S, 0 ≤ w x * signed x t) ↔ threshold S w ≤ n := by
  have mem (x : ℝ) : x ∈ reduced S w ↔ x ∈ S ∧ w x ≠ 0 := by simp [reduced]
  have sorted : (reduced S w).Pairwise (· < ·) := Finset.sortedLT_sort _ |>.pairwise
  unfold threshold
  cases eq : reduced S w with
  | nil =>
    refine ⟨fun _ => Nat.zero_le _,fun _ => pad S w [] ?_ n (Nat.zero_le _)⟩
    intro x hx
    have z : w x = 0 := by
      by_contra h
      have p := (mem x).mpr ⟨hx,h⟩
      simp [eq] at p
    simp [z]
  | cons a s =>
    rw [eq] at sorted
    have pair (x : ℝ) (hx : x ∈ a::s) : x ∈ S ∧ w x ≠ 0 := (mem x).mp (eq.symm ▸ hx)
    have nz (x : ℝ) (hx : x ∈ a::s) := (pair x hx).2
    constructor
    · rintro ⟨t,rfl,test⟩
      exact minimum w a s sorted nz t fun x hx => test _ (pair x hx).1
    · intro hn
      obtain ⟨t,ht,_,test⟩ := place w a s sorted nz
      refine pad S w t ?_ n (ht.trans_le hn)
      intro x hx
      by_cases z : w x = 0
      · simp [z]
      exact (test x (eq ▸ (mem x).mpr ⟨hx,z⟩)).le

end Signs

assert_kernel_only Signs.pad
assert_kernel_only Signs.exact_degree
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
