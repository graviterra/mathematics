import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphShift

/-! # The factored complete-graph Laplacian in arbitrary orientation -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Refocus Generic MeasureTheory
open scoped Topology InnerProductSpace

variable {Ω ι : Type}
namespace Network

variable [DecidableEq Ω] (B : Network Ω ι)
  (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [Fintype Ω]

def joins (i : ι) (v w : Ω) : Prop :=
  (v = B.l i ∧ w = B.r i) ∨ (v = B.r i ∧ w = B.l i)

def Full : Prop := ∀ v w, v ≠ w → ∃ i, B.joins i v w

omit [Fintype Ω] [DecidableEq Ω] in
theorem joins_unique {v w : Ω} {i j : ι} (a : B.joins i v w) (b : B.joins j v w) : i = j := by
  apply B.simple
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact b
  rcases b with h|h
  · exact .inr h.symm
  · exact .inl h.symm

variable [Fintype ι]

omit [DecidableEq Ω] [FiniteDimensional ℝ Y] [InnerProductSpace ℝ Y] in
theorem incident (all : B.Full) (v : Ω) (F : Ω → Y) (H : ι → Y)
    (z : F v = 0)
    (e : ∀ i w, B.joins i v w → H i = F w)
    (hz : ∀ i, v ≠ B.l i → v ≠ B.r i → H i = 0) :
    ∑ i, H i = ∑ w, F w := by
  classical
  let f (i : ι) (w : Ω) := if B.joins i v w then H i else 0
  have row (i : ι) : ∑ w, f i w = H i := by
    by_cases l : v = B.l i
    · simp [f,joins,l,B.apart]
    by_cases r : v = B.r i
    · simp [f,joins,r,(B.apart i).symm]
    simp [f,hz i l r]
  have col (w : Ω) : ∑ i, f i w = F w := by
    by_cases h : v = w
    · subst w
      rw [z]
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (by rintro (⟨a,b⟩|⟨b,a⟩) <;> exact B.apart i (a.symm.trans b))
    obtain ⟨i,hi⟩ := all v w h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact (if_pos hi).trans (e i w hi)
    intro j _ hj
    exact if_neg (fun h' => hj (B.joins_unique h' hi))
  exact (Finset.sum_congr rfl (fun i _ => (row i).symm)).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl (fun w _ => col w)))

def array (f : Ω → ℝ) (r : ℝ) (i : ι) := r * f (B.l i) * f (B.r i)

abbrev spring (k : ι → ℝ) := linearBonds (X := Pos Ω Y) (Y := Y) (B.edge Y) k

variable {Y}
omit [DecidableEq Ω] in
theorem row (all : B.Full) (f : Ω → ℝ) (r : ℝ) (x : Pos Ω Y) (v : Ω) :
    B.spring Y (B.array f r) x v =
      (B.c v*f v) • r • ∑ w, (B.c w*f w) • x w -
      (r * (∑ w, f w) * f v * B.c v^2) • x v := by
  classical
  let F := fun w => (r*f v*f w*B.c v) • (B.c w • x w - B.c v • x v)
  have coord (g : ι → Pos Ω Y) : (∑ i, g i) v = ∑ i, g i v :=
    map_sum (PiLp.proj 2 (fun _ : Ω => Y) v : Pos Ω Y →L[ℝ] Y) g _
  rw [spring,linearBonds_apply,assembled,coord]
  refine (B.incident Y all v F _ (by simp [F]) ?_ ?_).trans ?_
  · rintro i w (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [B.entry,B.left,edge_apply,array]; unfold F; module
    · rw [B.entry,B.right,edge_apply,array]; unfold F; module
  · intro i l r'
    rw [B.entry]
    simp [s,l,r']
  · simp only [F,Finset.mul_sum,Finset.sum_mul,Finset.sum_smul,Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by module

assert_kernel_only joins
assert_kernel_only Full
assert_kernel_only joins_unique
assert_kernel_only incident
assert_kernel_only array
assert_kernel_only spring
assert_kernel_only row
end Network
end TetraStereo.Engine.RingSaddle.Passage
end
