import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphNetwork

/-! # Physical realization of the scalar and vector edge slices -/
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

def dir (i : ι) : Pos Ω ℝ := (B.edge ℝ i).adjoint 1

theorem dir_apply (v : Ω) (i : ι) : B.dir i v = B.s v i * B.c v := by
  simp [dir,B.entry]

theorem axis (v : Ω) (i : ι) : ⟪B.move ℝ v 1,B.dir i⟫_ℝ = B.s v i := by
  rw [dir,ContinuousLinearMap.adjoint_inner_right,B.shift]
  simp

theorem dot (i j : ι) : ⟪B.dir i,B.dir j⟫_ℝ =
    B.s (B.l i) j * B.c (B.l i)^2 - B.s (B.r i) j * B.c (B.r i)^2 := by
  rw [dir,ContinuousLinearMap.adjoint_inner_left]
  change ⟪(1:ℝ),B.edge ℝ i (B.dir j)⟫_ℝ = _
  rw [edge_apply,dir_apply,dir_apply]
  simp
  ring

def proj (z : Y) : Pos Ω Y →ₗ[ℝ] Pos Ω ℝ where
  toFun x := WithLp.toLp 2 fun v => ⟪z,x v⟫_ℝ
  map_add' x y := by ext v; simp [inner_add_right]
  map_smul' t x := by ext v; simp [real_inner_smul_right]

def slices : Slices B.dir (B.edge Y) where
  proj := proj Y
  read z i x := by
    rw [dir,ContinuousLinearMap.adjoint_inner_left,edge_apply,edge_apply]
    simp [proj,inner_sub_right,real_inner_smul_right]
  lift z i y := by
    ext v
    change ⟪z,((B.edge Y i).adjoint y) v⟫_ℝ = ⟪z,y⟫_ℝ * B.dir i v
    rw [B.entry,real_inner_smul_right,B.dir_apply,mul_comm]

def Linked : Prop := ∀ i j, Relation.ReflTransGen
  (fun u v => B.s (B.l u) v ≠ 0 ∨ B.s (B.r u) v ≠ 0) i j

theorem linked (e : B.Linked) : Connected B.dir := by
  intro i j
  induction e i j with
  | refl => exact .refl
  | @tail u v _ h ih =>
    refine .tail ih ?_
    rw [real_inner_comm,B.dot]
    by_cases he : v = u
    · subst v
      rw [B.left,B.right]
      nlinarith [pow_pos (B.pos (B.l u)) 2,pow_pos (B.pos (B.r u)) 2]
    rcases B.only _ _ he with a|a
    · rw [a,zero_mul,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (h.resolve_left (not_not.mpr a))
        (pow_ne_zero _ (B.pos _).ne'))
    · rw [a,zero_mul,sub_zero]
      exact mul_ne_zero (h.resolve_right (not_not.mpr a)) (pow_ne_zero _ (B.pos _).ne')

assert_kernel_only dir
assert_kernel_only dir_apply
assert_kernel_only axis
assert_kernel_only dot
assert_kernel_only proj
assert_kernel_only slices
assert_kernel_only Linked
assert_kernel_only linked
end Network
end TetraStereo.Engine.RingSaddle.Passage
end
