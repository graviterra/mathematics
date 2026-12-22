import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefBranchTimes

/-!
# A connected triangle-free graph where one positive rest length does not suffice

The two labelled copies of K₃,₃ agree on the five bonds meeting the active
bond. The other four laws all change, as does the total force. The full
sampled phase nevertheless agrees for all six positions and velocities.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Bipartite

open Real Sum

/-- Undirected adjacency from exactly the pairs used by `edge`. -/
def Adjacent (u v : Vertex) : Prop :=
  ∃ e : Edge, (u = inl e.1 ∧ v = inr e.2) ∨ (u = inr e.2 ∧ v = inl e.1)

theorem connected (u v : Vertex) : Adjacent u v ∨ ∃ w, Adjacent u w ∧ Adjacent w v := by
  rcases u with i|i <;> rcases v with j|j
  · exact Or.inr ⟨inr 0,⟨(i,0),Or.inl ⟨rfl,rfl⟩⟩,⟨(j,0),Or.inr ⟨rfl,rfl⟩⟩⟩
  · exact Or.inl ⟨(i,j),Or.inl ⟨rfl,rfl⟩⟩
  · exact Or.inl ⟨(j,i),Or.inr ⟨rfl,rfl⟩⟩
  · exact Or.inr ⟨inl 0,⟨(0,i),Or.inr ⟨rfl,rfl⟩⟩,⟨(0,j),Or.inl ⟨rfl,rfl⟩⟩⟩

theorem triangle_free (u v w : Vertex) : Adjacent u v → Adjacent v w → ¬ Adjacent w u := by
  cases u <;> cases v <;> cases w <;> simp [Adjacent]

def activeBond : Stretch := ⟨1369/3,2,1,by norm_num,by norm_num,one_pos⟩
def before : Weights := original (r := 1) one_ne_zero
def after : Weights := changed (r := 1) one_ne_zero

theorem stiffness (e : Edge) :
    (bonds activeBond before e).k = 1369/3 ∧
    (bonds activeBond after e).k =
      1369/3 + (if e.1 = 0 ∨ e.2 = 0 then 0 else if e.1 = e.2 then 420 else -420) := by
  by_cases h : e = (0,0)
  · subst e
    norm_num [bonds,activeBond]
  · simp only [bonds,h,if_false,before,after,original,changed]
    split_ifs <;> norm_num

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Nontrivial Y]

/-- The unscaled example at π, including the scalar case Y = ℝ. -/
theorem same_graph :
    Stretch.active (bonds activeBond before) = {(0,0)} ∧
    Stretch.active (bonds activeBond after) = {(0,0)} ∧
    (∀ e : Edge, e.1 = 0 ∨ e.2 = 0 →
      bonds activeBond before e = bonds activeBond after e) ∧
    (∀ e : Edge, e.1 ≠ 0 → e.2 ≠ 0 →
      ((bonds activeBond before e).pull : Y → Y) ≠ (bonds activeBond after e).pull) ∧
    Work (field (Y := Y) activeBond before) (Stretch.energy (edge Y) (bonds activeBond before)) ∧
    Work (field (Y := Y) activeBond after) (Stretch.energy (edge Y) (bonds activeBond after)) ∧
    field (Y := Y) activeBond before ≠ field activeBond after ∧
    (complete (Y := Y) activeBond before).atTime π = (complete activeBond after).atTime π ∧
    travel (field (Y := Y) activeBond before) {π} = travel (field activeBond after) {π} ∧
    observation (field (Y := Y) activeBond before) {π} =
      observation (field activeBond after) {π} := by
  have h : 0 < activeBond.rest := by norm_num [activeBond]
  have g : (1:ℝ)*π = ((1:ℤ) : ℝ)*π := by simp
  refine ⟨active _ _ h,active _ _ h,fixed _ one_ne_zero,varied_pull _ one_ne_zero,
    work _ _,work _ _,different _ one_ne_zero,grid_phase _ one_ne_zero g,grid_reports _ one_ne_zero ?_⟩
  rintro t (rfl : t = π)
  exact ⟨1,g⟩

/-- For any chosen nonzero lag and prescribed active bond, choose the
other eight stiffnesses so that the complete phase agrees at every integer
multiple. A common schedule has equal observations exactly when it consists
entirely of such multiples. -/
theorem any_lag (a : Stretch) (ha : 0 < a.rest) {h : ℝ} (hh : h ≠ 0) :
    ∃ p q : Weights, Stretch.active (bonds a p) = {(0,0)} ∧
      Stretch.active (bonds a q) = {(0,0)} ∧
      (∀ e : Edge, e.1 = 0 ∨ e.2 = 0 → bonds a p e = bonds a q e) ∧
      (∀ e : Edge, e.1 ≠ 0 → e.2 ≠ 0 → ((bonds a p e).pull : Y → Y) ≠ (bonds a q e).pull) ∧
      field (Y := Y) a p ≠ field a q ∧
      (∀ m : ℤ, (complete (Y := Y) a p).atTime (m*h) = (complete a q).atTime (m*h)) ∧
      observation (field (Y := Y) a p) {h} = observation (field a q) {h} ∧
      (∀ L, observation (field (Y := Y) a p) L = observation (field a q) L ↔
        ∀ t ∈ L, ∃ m : ℤ, t = m*h) := by
  have hr := div_ne_zero pi_ne_zero hh
  refine ⟨original hr,changed hr,active _ _ ha,active _ _ ha,fixed _ hr,varied_pull _ hr,
    different _ hr,fun m => grid_phase _ hr (m := m) ?_,(grid_reports _ hr ?_).2,fun L => ?_⟩
  · rw [mul_left_comm,div_mul_cancel₀ _ hh]
  · rintro t (rfl : t = h)
    exact ⟨1,by rw [div_mul_cancel₀ _ hh,Int.cast_one,one_mul]⟩
  · rw [reports_iff]
    refine forall_congr' fun t => forall_congr' fun _ => exists_congr fun m => ?_
    constructor
    · intro e
      apply mul_left_cancel₀ hr
      rw [e,mul_left_comm,div_mul_cancel₀ _ hh]
    · intro e
      rw [e,mul_left_comm,div_mul_cancel₀ _ hh]

assert_kernel_only connected
assert_kernel_only triangle_free
assert_kernel_only stiffness
assert_kernel_only same_graph
assert_kernel_only any_lag

end TetraStereo.Engine.RingSaddle.Passage.Bipartite
end
