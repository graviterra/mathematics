import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphCoordinates
import TetraStereo.Engine.RingRotorRefGraphCutoff

/-! # Point-mass bipartite graphs satisfy the full finite-test interface -/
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

def Sided : Prop := ∀ i j, B.l i ≠ B.r j

theorem gram (i j : ι) (z : Y) :
    B.edge Y i ((B.edge Y j).adjoint z) = ⟪B.dir i,B.dir j⟫_ℝ • z := by
  rw [edge_apply,B.entry,B.entry,B.dot,smul_smul,smul_smul,← sub_smul]
  congr 1
  ring

theorem gram_nonneg (hb : B.Sided) (i j : ι) :
    ⟪B.dir i,B.dir j⟫_ℝ =
      B.c (B.l i)^2 * B.s (B.l i) j ^ 2 + B.c (B.r i)^2 * B.s (B.r i) j ^ 2 := by
  rw [B.dot]
  simp only [s,if_neg (hb i j),if_neg (hb j i).symm]
  split_ifs <;> ring

theorem support (hb : B.Sided) (i j : ι) :
    ⟪B.dir i,B.dir j⟫_ℝ ≠ 0 ↔ B.l j = B.l i ∨ B.r j = B.r i := by
  have l := B.pos (B.l i)
  have r := B.pos (B.r i)
  rw [B.dot]
  simp only [s,if_neg (hb i j),if_neg (hb j i).symm]
  split_ifs with x y y
  · rw [iff_true_intro (Or.inl x.symm : B.l j = B.l i ∨ B.r j = B.r i)]
    simp
    positivity
  · simp [x,Ne.symm y,(B.pos (B.l j)).ne']
  · simp [y,Ne.symm x,(B.pos (B.r j)).ne']
  · simp [Ne.symm x,Ne.symm y]

def bipartite (hb : B.Sided) (he : B.Linked) : Bipartite Ω (B.edge Y) where
  toIncidence := B.incidence Y
  L := B.l
  R := B.r
  apart := hb
  inj i j l r := B.simple i j (.inl ⟨l,r⟩)
  left := B.left
  right := B.right
  ends _ _ := B.ends.mp
  gram i j := ⟪B.dir i,B.dir j⟫_ℝ
  entry := B.gram Y
  nonneg i j := by rw [B.gram_nonneg hb]; positivity
  support := B.support hb
  connected i j := by
    induction B.linked he i j with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih (by rwa [real_inner_comm])

theorem masses (hb : B.Sided) (he : B.Linked) : Graph.MassGram (B.bipartite Y hb he) := by
  intro i
  exact ⟨_,_,pow_pos (B.pos (B.l i)) 2,pow_pos (B.pos (B.r i)) 2,B.gram_nonneg hb i⟩

assert_kernel_only Sided
assert_kernel_only gram
assert_kernel_only gram_nonneg
assert_kernel_only support
assert_kernel_only bipartite
assert_kernel_only masses
end Network
end TetraStereo.Engine.RingSaddle.Passage
end
