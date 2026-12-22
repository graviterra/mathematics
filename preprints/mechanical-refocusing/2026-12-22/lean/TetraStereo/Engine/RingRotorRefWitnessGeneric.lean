import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessBase

/-! # Algebraic rank tests on subsets of edges or vertices -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Set
variable {κ D : Type} [Fintype κ]

def Often (P : (ι → ℝ) → Prop) : Prop :=
  ∃ p : MvPolynomial ι ℝ, p ≠ 0 ∧ ∀ w, MvPolynomial.eval w p ≠ 0 → P w

variable {P Q : (ι → ℝ) → Prop}

omit [Fintype ι] [DecidableEq ι] in
theorem Often.and (p : Often P) (q : Often Q) : Often fun w => P w ∧ Q w := by
  obtain ⟨f,hf,p⟩ := p
  obtain ⟨g,hg,q⟩ := q
  refine ⟨f*g,mul_ne_zero hf hg,fun w h => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at h
  exact ⟨p w h.1,q w h.2⟩

omit [DecidableEq ι] in
theorem Often.pick (p : Often P) : ∃ w, (∀ i, 0 < w i) ∧ P w := by
  obtain ⟨f,hf,p⟩ := p
  have op : IsOpen (⋂ i, {x : ι → ℝ | 0 < x i}) :=
    isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  obtain ⟨w,hw,he⟩ := (generic_poly hf).inter_open_nonempty _ op
    ⟨fun _ => 1,mem_iInter.mpr fun _ => (show (0:ℝ) < 1 by exact zero_lt_one)⟩
  exact ⟨w,mem_iInter.mp hw,p w he⟩

def Columns (A : Finset D) (R : κ → D → ℝ) : Prop :=
  ∀ c : D → ℝ, (∀ p, ∑ i ∈ A, c i * R p i = 0) → ∀ i ∈ A, c i = 0

omit [Fintype ι] [DecidableEq ι] in
theorem often_rank (A : Finset D) (R : (ι → ℝ) → κ → D → ℝ)
    (pol : ∀ k i, ∃ f : MvPolynomial ι ℝ, ∀ z, MvPolynomial.eval z f = R z k i)
    (hr : Columns A (R w)) : Often fun z => Columns A (R z) := by
  classical
  choose f hf using pol
  let M : Matrix κ A (MvPolynomial ι ℝ) := Matrix.of fun k i => f k i
  let N (z : ι → ℝ) := M.map (MvPolynomial.eval z)
  let p := (Mᵀ * M).det
  have eq (z : ι → ℝ) : MvPolynomial.eval z p = ((N z)ᵀ * N z).det := by
    unfold p
    rw [RingHom.map_det]
    congr 1
    ext
    simp [N,mul_apply]
  have col (z : ι → ℝ) (k : κ) (c : D → ℝ) :
      (N z *ᵥ (fun i : A => c i)) k = ∑ i ∈ A, c i * R z k i := by
    rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    simp [N,M,hf,mul_comm]
  have nz : MvPolynomial.eval w p ≠ 0 := by
    rw [eq]
    intro h
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    rw [← mulVec_mulVec,mulVec_transpose] at he
    have hz : N w *ᵥ v = 0 := by
      rw [← dotProduct_self_eq_zero,dotProduct_mulVec,he,zero_dotProduct]
    let c (i : D) := if hi : i ∈ A then v ⟨i,hi⟩ else 0
    have ec : (fun i : A => c i) = v := funext fun i => by simp [c,i.property]
    have hn := hr c fun k => by rw [← col,ec,hz]; rfl
    exact hv (funext fun i => (congrFun ec i).symm.trans (hn i i.property))
  refine ⟨p,fun ep => nz (by rw [ep,map_zero]),?_⟩
  intro z hp c hc i hi
  have hn : N z *ᵥ (fun j : A => c j) = 0 := funext fun k => (col z k c).trans (hc k)
  by_contra he
  apply hp
  rw [eq]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  exact ⟨_,fun e => he (congrFun e (⟨i,hi⟩ : A)),
    by rw [← mulVec_mulVec,hn,mulVec_zero]⟩

def reading (S : Finset Ω) (w : ι → ℝ) (n : ℕ) (v : Ω → ℝ) :=
  v ⬝ᵥ B.block S w ^ n *ᵥ v

theorem read_poly (S : Finset Ω) (n : ℕ) (v : Ω → ℝ) :
    ∃ f : MvPolynomial ι ℝ, ∀ w, MvPolynomial.eval w f = B.reading S w n v := by
  let M := stiffness (fun i j => MvPolynomial.C (B.vec i j))
    (fun i => if i ∈ B.edges S then MvPolynomial.X i else 0)
  refine ⟨(fun j => MvPolynomial.C (v j)) ⬝ᵥ M^n *ᵥ (fun j => MvPolynomial.C (v j)),?_⟩
  intro z
  have h : (M^n).map (MvPolynomial.eval z) = B.block S z ^ n := by
    rw [Matrix.map_pow,map_stiffness]
    unfold block part
    simp [apply_ite (MvPolynomial.eval z)]
  have e (x y : Ω) := congrArg (fun A : Matrix Ω Ω ℝ => A x y) h
  simp only [map_apply] at e
  simp [reading,dotProduct,mulVec,e]

assert_kernel_only Often.and
assert_kernel_only Often.pick
assert_kernel_only Columns
assert_kernel_only often_rank
assert_kernel_only reading
assert_kernel_only read_poly
end TetraStereo.Engine.RingSaddle.Passage.Network
end
