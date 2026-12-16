import TetraStereo.Combinatorics.UniversalPoseDuoHinge

/-! # Arbitrarily many essential poses on one graph of sixteen sites

Fix a grid size. The tilt is the same at every grid point. The lower
six-ring stays fixed throughout the rotation of the upper one. Only
the designated finite set of poses is tested for joint orientation.
The metric and clearance estimates apply to the entire motion.
-/
namespace TetraStereo.Combinatorics.Universal.Pose.Duo
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

theorem separation (p v : ℝ) (hv : 0 < v) (i j : Atom) (ne : i ≠ j) :
    1 ≤ ‖pose p v i - pose p v j‖^2 := by
  obtain ⟨a,b,c,_⟩ := upper_basis p v
  obtain ⟨d,e,f,_⟩ := lower_basis
  cases i <;> cases j
  · exact spaced _ _ 0 a b c _ _ (fun h => ne (congrArg Sum.inl h))
  · exact across p v hv _ _
  · rw [norm_sub_rev]; exact across p v hv _ _
  exact spaced _ _ Grid.baseAxis d e f _ _ (fun h => ne (congrArg Sum.inr h))

theorem injective (p v : ℝ) (hv : 0 < v) : Function.Injective (pose p v) := by
  intro i j h
  by_contra ne
  have u := separation p v hv i j ne
  norm_num [h] at u

theorem unit_edges (p v : ℝ) (i j : Atom) (e : edge i j) :
    ‖pose p v i - pose p v j‖^2 = 1 := by
  obtain ⟨a,b,c,_⟩ := upper_basis p v
  obtain ⟨x,y,z,_⟩ := lower_basis
  cases i <;> cases j
  · exact bonds _ _ 0 a b c _ _ e
  · obtain ⟨rfl,rfl⟩ := e
    change ‖upper p v 5 - lower 5‖^2 = 1
    rw [(pins p v).2.1,(pins p v).2.2,zero_sub,norm_neg,Grid.normSq]
    norm_num [Grid.baseAxis,Matrix.cons_val_two]
  · exact False.elim e
  exact bonds _ _ Grid.baseAxis x y z _ _ e

theorem clearance (p v : ℝ) (hv : 0 < v) {i j k l : Atom} (ij : edge i j) (kl : edge k l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let f := pose p v
    1/2 ≤ ‖(f i+s • (f j-f i))-(f k+t • (f l-f k))‖^2 := by
  have g := Sharp.clearance hs ht (separation p v hv i k ik) (separation p v hv i l il)
    (separation p v hv j k jk) (separation p v hv j l jl)
  rw [unit_edges p v _ _ ij,unit_edges p v _ _ kl] at g
  simpa only [show (1:ℝ)-(1+1)/4 = 1/2 by norm_num] using g

/-- Each pose contributes its two alkene tests. -/
def pair (f : Atom → V) (m : V) :=
  reads (f ∘ Sum.inr) m ∧ reads (f ∘ Sum.inl) m

def sample (n : ℕ) (i : Fin (n+1)) := pose (Grid.node n i.val) (Grid.tilt n)

theorem pair_iff (n : ℕ) (i : Fin (n+1)) (m : V) :
    pair (sample n i) m ↔ Grid.both n i m := by
  refine and_congr ?_ ?_
  · obtain ⟨_,_,_,h,k⟩ := lower_basis
    exact transfer up back Grid.baseAxis Grid.baseAxis Grid.baseRay m (s := -1) (d := 1)
      (by norm_num) one_pos k (by rwa [one_smul])
  let p := Grid.node n i.val
  let v := Grid.tilt n
  exact transfer (U p v) (W p) 0 (Grid.axis p v) (Grid.ray p v) m
    (s := 1 / Real.sqrt (5+v^2)) (by positivity) (factor_pos v) rfl
    (upper_basis p v).2.2.2

theorem unbounded (n : ℕ) (hn : 2 ≤ n) (s : Set (Fin (n+1))) :
    ((∃ m, ∀ i ∈ s, pair (sample n i) m) ↔ s ≠ Set.univ) ∧
    (s ≠ Set.univ → ∃ m, Grid.IsRatVec m ∧ ∀ i ∈ s, pair (sample n i) m) := by
  simp only [pair_iff]
  exact Grid.poses n hn s

assert_kernel_only separation
assert_kernel_only injective
assert_kernel_only unit_edges
assert_kernel_only clearance
assert_kernel_only pair_iff
assert_kernel_only unbounded
end
end TetraStereo.Combinatorics.Universal.Pose.Duo
