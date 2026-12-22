import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessFrame

/-! # Completeness realizes every symmetric matrix with zero row sums -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

omit [Fintype Ω] in
theorem lookup (w : ι → ℝ) (S : Finset Ω) (x y : Ω) :
    B.block S w x y = ∑ i ∈ B.edges S, w i * B.vec i x * B.vec i y := by
  rw [block,stiffness,of_apply,edges,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [part,mem_edges]
  split <;> simp

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
theorem vec_away {i : ι} (l : a ≠ B.l i) (r : a ≠ B.r i) : B.vec i a = 0 := by
  simp [vec,point,l,r]

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
theorem vec_left (i : ι) : B.vec i (B.l i) = B.c (B.l i) := by
  simp [vec,point,B.apart i]

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
theorem vec_right (i : ι) : B.vec i (B.r i) = -B.c (B.r i) := by
  simp [vec,point,(B.apart i).symm]

omit [Fintype Ω] in
theorem lookup_edge (w : ι → ℝ) {i : ι} (hi : i ∈ B.edges S) :
    B.block S w (B.l i) (B.r i) = w i * B.c (B.l i) * -B.c (B.r i) := by
  rw [B.lookup,Finset.sum_eq_single_of_mem i hi,B.vec_left,B.vec_right]
  intro j _ ne
  rcases B.only i j ne with h|h
  · have e := mt B.ends.mpr (not_not.mpr h)
    rw [B.vec_away (not_or.mp e).1 (not_or.mp e).2,mul_zero,zero_mul]
  have e := mt B.ends.mpr (not_not.mpr h)
  rw [B.vec_away (not_or.mp e).1 (not_or.mp e).2,mul_zero]

theorem realize {t : ℝ} (cl : B.Clique S) (eq : B.same S t)
    (A : Matrix Ω Ω ℝ) (sy : ∀ i j, A i j = A j i)
    (away : ∀ i ∉ S, ∀ j, A i j = 0) (zero : ∀ i, ∑ j, A i j = 0) :
    ∃ w, B.block S w = A := by
  let w (i : ι) := -A (B.l i) (B.r i) / t^2
  let K := B.block S w
  have ke {i : ι} (hi : i ∈ B.edges S) : K (B.l i) (B.r i) = A (B.l i) (B.r i) := by
    obtain ⟨l,r⟩ := B.mem_edges.mp hi
    have ne := (B.pos (B.l i)).ne'
    rw [eq _ l] at ne
    unfold K w
    rw [B.lookup_edge _ hi,eq _ l,eq _ r]
    field_simp
  have ks (i j : Ω) : K i j = K j i := by
    simpa [K,block] using (stiffness_selfadjoint B.vec (B.part S w)).apply j i
  have ko (i : Ω) (hi : i ∉ S) (j : Ω) : K i j = 0 := by
    unfold K
    rw [B.lookup]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨l,r⟩ := B.mem_edges.mp hk
    rw [B.vec_away (i := k) (a := i) (fun h => hi (h.symm ▸ l)) (fun h => hi (h.symm ▸ r)),mul_zero,zero_mul]
  have same_off (i j : Ω) (ne : i ≠ j) : K i j = A i j := by
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := cl i hi j hj ne
        · exact ke (B.mem_edges.mpr ⟨hi,hj⟩)
        rw [ks,sy]
        exact ke (B.mem_edges.mpr ⟨hj,hi⟩)
      rw [ks,sy,ko _ hj,away _ hj]
    rw [ko _ hi,away _ hi]
  have kz (i : Ω) : ∑ j, K i j = 0 := by
    have k : K *ᵥ (fun _ => 1) = 0 := by
      apply B.null
      intro e he
      obtain ⟨l,r⟩ := B.mem_edges.mp he
      rw [B.dot_vec,eq _ l,eq _ r,sub_self]
    simpa [mulVec,dotProduct] using congrFun k i
  refine ⟨w,?_⟩
  ext i j
  by_cases ne : i = j
  · subst j
    have z : ∑ j, (K i j - A i j) = 0 := by rw [Finset.sum_sub_distrib,kz,zero,sub_zero]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ e => by rw [same_off i j e.symm,sub_self])] at z
    exact sub_eq_zero.mp z
  exact same_off i j ne

assert_kernel_only lookup
assert_kernel_only vec_away
assert_kernel_only vec_left
assert_kernel_only vec_right
assert_kernel_only lookup_edge
assert_kernel_only realize
end TetraStereo.Engine.RingSaddle.Passage.Network
end
