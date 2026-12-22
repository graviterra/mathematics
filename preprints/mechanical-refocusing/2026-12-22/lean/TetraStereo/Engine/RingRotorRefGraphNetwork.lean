import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphRecovery

/-! # Arbitrary oriented simple graphs with mass-weighted coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Refocus Generic MeasureTheory
open scoped Topology InnerProductSpace

variable {Ω ι : Type}

/-- The coordinate scale c at a vertex is the reciprocal square root of its mass. -/
structure Network (Ω ι : Type) where
  l : ι → Ω
  r : ι → Ω
  apart : ∀ i, l i ≠ r i
  simple : ∀ i j, ((l i = l j ∧ r i = r j) ∨ (l i = r j ∧ r i = l j)) → i = j
  c : Ω → ℝ
  pos : ∀ v, 0 < c v

namespace Network

abbrev Pos (Ω Y : Type) := PiLp 2 (fun _ : Ω => Y)

variable [DecidableEq Ω] (B : Network Ω ι)
  (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

def s (v : Ω) (i : ι) := if v = B.l i then (1:ℝ) else if v = B.r i then -1 else 0

theorem left (i : ι) : B.s (B.l i) i = 1 := by simp [s]
theorem right (i : ι) : B.s (B.r i) i = -1 := by simp [s,(B.apart i).symm]

theorem ends {v : Ω} {i : ι} : B.s v i ≠ 0 ↔ v = B.l i ∨ v = B.r i := by
  unfold s
  split_ifs <;> simp_all

theorem only (i j : ι) (hj : j ≠ i) : B.s (B.l i) j = 0 ∨ B.s (B.r i) j = 0 := by
  by_contra! h
  apply hj
  symm
  rcases B.ends.mp h.1 with a|a <;> rcases B.ends.mp h.2 with b|b
  · exact (B.apart i (a.trans b.symm)).elim
  · exact B.simple i j (.inl ⟨a,b⟩)
  · exact B.simple i j (.inr ⟨a,b⟩)
  · exact (B.apart i (a.trans b.symm)).elim

variable [Fintype Ω]

def edge (i : ι) : Pos Ω Y →L[ℝ] Y :=
  B.c (B.l i) • PiLp.proj 2 (fun _ : Ω => Y) (B.l i) -
  B.c (B.r i) • PiLp.proj 2 (fun _ : Ω => Y) (B.r i)

def unit (v : Ω) : Y →L[ℝ] Pos Ω Y := (PiLp.proj 2 (fun _ : Ω => Y) v).adjoint

theorem unit_apply (v : Ω) (z : Y) (w : Ω) :
    unit Y v z w = if w = v then z else 0 := by
  have h : unit Y v z = WithLp.toLp 2 (fun w => if w = v then z else 0) := by
    apply ext_inner_right ℝ
    intro x
    rw [unit,ContinuousLinearMap.adjoint_inner_left,PiLp.inner_apply,Finset.sum_eq_single v]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [h]

def move (v : Ω) : Y →L[ℝ] Pos Ω Y := (B.c v)⁻¹ • unit Y v

variable {Y}

omit [DecidableEq Ω] [FiniteDimensional ℝ Y] in
theorem edge_apply (i : ι) (x : Pos Ω Y) :
    B.edge Y i x = B.c (B.l i) • x (B.l i) - B.c (B.r i) • x (B.r i) := rfl

theorem shift (v : Ω) (i : ι) (z : Y) : B.edge Y i (B.move Y v z) = B.s v i • z := by
  rw [edge_apply,move,ContinuousLinearMap.smul_apply,PiLp.smul_apply,PiLp.smul_apply,
      unit_apply,unit_apply]
  by_cases l : v = B.l i
  · subst v
    simp [s,(B.apart i).symm,smul_inv_smul₀ (B.pos _).ne']
  by_cases r : v = B.r i
  · subst v
    simp [s,B.apart i,(B.apart i).symm,smul_inv_smul₀ (B.pos _).ne']
  simp [s,l,r,Ne.symm l,Ne.symm r]

omit [DecidableEq Ω] in
theorem coord (v : Ω) (x : Pos Ω Y) : (unit Y v).adjoint x = x v := by
  rw [unit,ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem entry (v : Ω) (i : ι) (z : Y) :
    ((B.edge Y i).adjoint z) v = (B.s v i * B.c v) • z := by
  apply ext_inner_left ℝ
  intro t
  rw [real_inner_smul_right,← coord,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  have eq : unit Y v t = B.c v • B.move Y v t := by
    rw [move,ContinuousLinearMap.smul_apply,smul_inv_smul₀ (B.pos _).ne']
  rw [eq,map_smul,B.shift,real_inner_smul_left,real_inner_smul_left]
  ring

variable (Y)
def incidence : Incidence Ω (B.edge Y) where
  move := B.move Y
  s := B.s
  shift := B.shift
  sign v i := by unfold s; split_ifs <;> simp
  simple i := ⟨B.l i,B.r i,B.left i,B.right i,B.only i⟩

assert_kernel_only s
assert_kernel_only left
assert_kernel_only right
assert_kernel_only ends
assert_kernel_only only
assert_kernel_only unit_apply
assert_kernel_only edge_apply
assert_kernel_only shift
assert_kernel_only coord
assert_kernel_only entry
assert_kernel_only incidence
end Network
end TetraStereo.Engine.RingSaddle.Passage
end
