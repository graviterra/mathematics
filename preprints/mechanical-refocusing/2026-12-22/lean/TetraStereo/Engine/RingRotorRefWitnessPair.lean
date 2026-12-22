import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessUnequal

/-! # A polynomial test for every induced subgraph, with isolation of a new star -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Polynomial

def row (S : Finset Ω) (w : ι → ℝ) (p : Depth Ω) (i : ι) :=
  B.reading S w p.val (B.vec i)

def Pairs (S : Finset Ω) (w : ι → ℝ) : Prop :=
  ∀ c : ι → ℝ, (∀ p q, ∑ i ∈ B.edges S, c i * B.row S w p i * B.row S w q i = 0) →
    ∀ i ∈ B.edges S, c i = 0

theorem often_pairs (h : B.Pairs S w) : Often fun z => B.Pairs S z := by
  let R (z : ι → ℝ) (p : Depth Ω × Depth Ω) (i : ι) :=
    B.row S z p.1 i * B.row S z p.2 i
  have pol (p : Depth Ω × Depth Ω) (i : ι) : ∃ f : MvPolynomial ι ℝ,
      ∀ z, MvPolynomial.eval z f = R z p i := by
    obtain ⟨f,hf⟩ := B.read_poly S p.1.val (B.vec i)
    obtain ⟨g,hg⟩ := B.read_poly S p.2.val (B.vec i)
    exact ⟨f*g,fun z => by rw [map_mul,hf,hg]; rfl⟩
  obtain ⟨f,hf,hz⟩ := often_rank (w := w) (B.edges S) R pol
    (fun c eq => h c (fun p q => by simpa only [R,← mul_assoc] using eq (p,q)))
  exact ⟨f,hf,fun z he c hc => hz z he c fun p =>
    by simpa only [R,← mul_assoc] using hc p.1 p.2⟩

def fresh (S : Finset Ω) (d : Ω) := B.edges (insert d S) \ B.edges S

def neighbor (d : Ω) (i : ι) := if B.l i = d then B.r i else B.l i

omit [Fintype Ω] in
theorem corner {i : ι} (he : i ∈ B.fresh S d) :
    B.neighbor d i ∈ S ∧
      ((B.l i = d ∧ B.r i = B.neighbor d i) ∨ (B.r i = d ∧ B.l i = B.neighbor d i)) := by
  obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp he
  rw [mem_edges] at hi hj
  by_cases l : B.l i = d
  · have ne : B.r i ≠ d := (B.apart i).symm.trans_eq l
    exact ⟨by simpa [neighbor,l] using (Finset.mem_insert.mp hi.2).resolve_left ne,
      Or.inl ⟨l,by simp [neighbor,l]⟩⟩
  have h := (Finset.mem_insert.mp hi.1).resolve_left l
  exact ⟨by simpa [neighbor,l] using h,
    Or.inr ⟨(Finset.mem_insert.mp hi.2).resolve_right (fun h' => hj ⟨h,h'⟩),
    by simp [neighbor,l]⟩⟩

omit [Fintype Ω] in
theorem neighbor_unique {i j : ι} (hi : i ∈ B.fresh S d) (hj : j ∈ B.fresh S d)
    (h : B.neighbor d i = B.neighbor d j) : i = j := by
  apply B.simple
  rcases (B.corner hi).2 with ⟨a,b⟩|⟨a,b⟩ <;> rcases (B.corner hj).2 with ⟨c,e⟩|⟨c,e⟩ <;>
    simp [a,b,c,e,h]

theorem fresh_eval {i : ι} (he : i ∈ B.fresh S d) (M : Matrix Ω Ω ℝ) :
    B.vec i ⬝ᵥ M *ᵥ B.vec i =
      (B.point (B.neighbor d i) - B.point d) ⬝ᵥ M *ᵥ (B.point (B.neighbor d i) - B.point d) := by
  unfold vec
  rcases (B.corner he).2 with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,← neg_sub (B.point (B.neighbor d i)),mulVec_neg,neg_dotProduct,dotProduct_neg,
      neg_neg]
  rw [a,b]

theorem fresh_row (hd : d ∉ S) {i : ι} (he : i ∈ B.fresh S d) (p : Depth Ω) :
    B.row S w p i = if p.val = 0 then B.c (B.neighbor d i)^2 + B.c d^2
      else B.reading S w p.val (B.point (B.neighbor d i)) := by
  have ne : B.neighbor d i ≠ d := fun e => hd (e ▸ (B.corner he).1)
  rw [row,reading,B.fresh_eval he]
  split
  · next h => rw [h,pow_zero,one_mulVec,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      self,self,B.distinct ne,B.distinct ne.symm]; ring
  next h =>
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h
    have e : B.block S w ^ p.val *ᵥ B.point d = 0 := by
      rw [hn,pow_succ,← mulVec_mulVec,B.off hd,mulVec_zero]
    rw [reading,mulVec_sub,e,sub_zero,sub_dotProduct,B.power_symm _ _ _ (B.point d),
      e,dotProduct_zero,sub_zero]

assert_kernel_only row
assert_kernel_only Pairs
assert_kernel_only often_pairs
assert_kernel_only fresh
assert_kernel_only neighbor
assert_kernel_only corner
assert_kernel_only neighbor_unique
assert_kernel_only fresh_eval
assert_kernel_only fresh_row
end TetraStereo.Engine.RingSaddle.Passage.Network
end
