import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphNetwork
import TetraStereo.Engine.RingRotorRefModalExtend

/-! # Connected induced subgraphs in a fixed coordinate space -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

def point (a : Ω) : Ω → ℝ := Pi.single a (B.c a)

def vec (i : ι) := B.point (B.l i) - B.point (B.r i)

def edges (S : Finset Ω) := Finset.univ.filter (fun i => B.l i ∈ S ∧ B.r i ∈ S)

def Joined (S : Finset Ω) : Prop :=
  ∀ x : Ω → ℝ, (∀ i ∈ B.edges S, x (B.l i) = x (B.r i)) → ∀ a ∈ S, ∀ b ∈ S, x a = x b

def Adj (a b : Ω) : Prop :=
  ∃ i, (B.l i = a ∧ B.r i = b) ∨ (B.r i = a ∧ B.l i = b)

def Clique (S : Finset Ω) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → B.Adj a b

omit [Fintype Ω] [DecidableEq ι] in
@[simp] theorem mem_edges {i : ι} : i ∈ B.edges S ↔ B.l i ∈ S ∧ B.r i ∈ S := by
  simp [edges]

omit [Fintype Ω] [DecidableEq ι] in
theorem edge_sub (h : S ⊆ T) : B.edges S ⊆ B.edges T := by
  intro i hi
  rw [mem_edges] at *
  exact ⟨h hi.1,h hi.2⟩

def part (S : Finset Ω) (w : ι → ℝ) (i : ι) := if i ∈ B.edges S then w i else 0

def block (S : Finset Ω) (w : ι → ℝ) := stiffness B.vec (B.part S w)

omit [Fintype Ω] in
theorem block_reduce (h : S ⊆ T) (w : ι → ℝ) :
    B.block T (B.part S w) = B.block S w := by
  have e : B.part T (B.part S w) = B.part S w := by
    funext i
    by_cases hi : i ∈ B.edges S
    · rw [part,if_pos (B.edge_sub h hi)]
    · simp [part,hi]
  rw [block,block,e]

theorem block_apply (S : Finset Ω) (w : ι → ℝ) (x : Ω → ℝ) :
    B.block S w *ᵥ x = ∑ i ∈ B.edges S, (w i * (B.vec i ⬝ᵥ x)) • B.vec i := by
  rw [block,stiffness_apply,edges,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [part,mem_edges]
  split <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem dot_point (a : Ω) (x : Ω → ℝ) : B.point a ⬝ᵥ x = B.c a * x a := by
  simp [point]

omit [Fintype ι] [DecidableEq ι] in
theorem dot_vec (i : ι) (x : Ω → ℝ) :
    B.vec i ⬝ᵥ x = B.c (B.l i) * x (B.l i) - B.c (B.r i) * x (B.r i) := by
  rw [vec,sub_dotProduct,dot_point,dot_point]

theorem null (x : Ω → ℝ) (h : ∀ i ∈ B.edges S, B.vec i ⬝ᵥ x = 0) :
    B.block S w *ᵥ x = 0 := by
  rw [block_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [h i hi,mul_zero,zero_smul]

theorem off (h : a ∉ S) : B.block S w *ᵥ B.point a = 0 := by
  apply B.null
  intro i hi
  obtain ⟨l,r⟩ := (B.mem_edges.mp hi)
  have hl : B.l i ≠ a := fun he => h (he ▸ l)
  have hr : B.r i ≠ a := fun he => h (he ▸ r)
  rw [dot_vec]
  simp [point,hl,hr]

theorem power_symm (S : Finset Ω) (w : ι → ℝ) (n : ℕ) (x y : Ω → ℝ) :
    x ⬝ᵥ B.block S w ^ n *ᵥ y = y ⬝ᵥ B.block S w ^ n *ᵥ x := by
  have hs := (stiffness_selfadjoint B.vec (B.part S w)).pow n
  have he : (B.block S w ^ n)ᵀ = B.block S w ^ n := by
    simpa only [conjTranspose_eq_transpose_of_trivial,block] using hs.eq
  rw [dotProduct_mulVec,← mulVec_transpose,he,dotProduct_comm]

assert_kernel_only point
assert_kernel_only vec
assert_kernel_only edges
assert_kernel_only Joined
assert_kernel_only Adj
assert_kernel_only Clique
assert_kernel_only mem_edges
assert_kernel_only edge_sub
assert_kernel_only block_reduce
assert_kernel_only block_apply
assert_kernel_only dot_point
assert_kernel_only dot_vec
assert_kernel_only null
assert_kernel_only off
assert_kernel_only power_symm
end TetraStereo.Engine.RingSaddle.Passage.Network
end
