import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransferMotion
import TetraStereo.Engine.RingRotorRefGermPhase

/-!
# Why each sampled return matters for a stationary germ

The rival adds the graph y = 2 - x to the reference diagonal. Closing
strict-budget tickets includes both graphs even at budget zero. Every
diagonal germ except the one at x = 1 misses the additional branch.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus.Shifted

open Set Real Filter
open scoped Topology

/-- A closed endpoint relation reached in full from rest gives the
entire observation if positive launch speeds add no endpoint pairs. -/
theorem reports {F : ℝ → ℝ} {L : Set ℝ} {R : ℝ → ℝ → Prop}
    (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hr : IsClosed {z : Ticket ℝ | R z.1 z.2.1})
    (ha : ∀ t ∈ L, ∀ x u, R x (hc.atTime t (x,u)).1)
    (hb : ∀ x y, R x y → ∃ t ∈ L, (hc.atTime t (x,0)).1 = y)
    (x y b : ℝ) : (x,y,b) ∈ observation F L ↔ 0 ≤ b ∧ R x y := by
  constructor
  · intro he
    refine ⟨nonnegative (F := F) (L := L) (x := x) (y := y) he,?_⟩
    have hs : observation F L ⊆ {z : Ticket ℝ | R z.1 z.2.1} := by
      refine closure_minimal ?_ hr
      rintro ⟨a,c,r⟩ ⟨_,⟨q,v,t,m,ht,rfl,rfl,rfl⟩,_⟩
      simpa only [Complete.atTime,hc.actual hd m] using ha t ht (q 0) (v 0)
    exact hs he
  · rintro ⟨h,hxy⟩
    obtain ⟨t,ht,hy⟩ := hb x y hxy
    let f (r : ℝ) := (x,y,r)
    have hs : closure (Ioi (0:ℝ)) ⊆ f ⁻¹' observation F L := by
      refine closure_minimal ?_ (isClosed_closure.preimage (by unfold f; fun_prop))
      intro r hp
      refine subset_closure (s := possible (travel F L))
        ⟨0,⟨_,_,t,hc.run (x,0),ht,by rw [hc.start],hy,?_⟩,hp⟩
      simp [hc.start,kinetic]
    rw [closure_Ioi] at hs
    exact hs h

theorem reference_reports (x y b : ℝ) :
    (x,y,b) ∈ observation reference times ↔ 0 ≤ b ∧ y = x := by
  refine reports (R := fun a c => c = a) reference_split.complete reference_split.regular
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ ?_ x y b
  · intro t ht a u
    rw [reference_samples ht]
  · rintro a _ rfl
    exact ⟨π,by simp [times],by rw [reference_samples (by simp [times])]⟩

theorem rival_reports (x y b : ℝ) :
    (x,y,b) ∈ observation rival times ↔ 0 ≤ b ∧ (y = x ∨ y = 2-x) := by
  have hr : IsClosed {z : Ticket ℝ | z.2.1 = z.1 ∨ z.2.1 = 2 - z.1} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).union
      (isClosed_eq (by fun_prop) (by fun_prop))
  refine reports (R := fun a c => c = a ∨ c = 2-a) rival_complete rival_analytic.contDiff
    hr ?_ ?_ x y b
  · intro t ht a u
    rcases (show t = π ∨ t = 2*π by simpa [times] using ht) with rfl|rfl
    · exact Or.inr (by rw [rival_pi])
    · exact Or.inl (by rw [rival_two_pi])
  · rintro a _ (rfl|rfl)
    · exact ⟨2*π,by simp [times],by rw [rival_two_pi]⟩
    · exact ⟨π,by simp [times],by rw [rival_pi]⟩

theorem same_germ_iff (x : ℝ) : SameGerm reference rival times times x ↔ x ≠ 1 := by
  constructor
  · rintro he rfl
    obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
    have hi : dist ((1+r/2,1-r/2,0) : Ticket ℝ) (1,1,0) < r := by
      simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt]
      constructor
      · constructor <;> linarith
      · constructor <;> constructor <;> linarith
    have hb := h hi
    rw [reference_reports,rival_reports] at hb
    have bad := (hb.mpr ⟨le_rfl,Or.inr (by ring)⟩).2
    linarith
  · intro hx
    have ho : IsOpen {z : Ticket ℝ | z.2.1 ≠ 2-z.1} :=
      (isClosed_eq (by fun_prop : Continuous (fun z : Ticket ℝ => z.2.1))
        (by fun_prop : Continuous (fun z : Ticket ℝ => 2-z.1))).isOpen_compl
    have hm : (x,x,0) ∈ {z : Ticket ℝ | z.2.1 ≠ 2-z.1} := by
      change x ≠ 2-x
      intro h
      exact hx (by linarith)
    filter_upwards [ho.mem_nhds hm] with z hz
    rcases z with ⟨a,c,r⟩
    change c ≠ 2-a at hz
    simp only [reference_reports,rival_reports,hz,or_false]

theorem zero_budget :
    (0,0,0) ∈ observation reference times ∧ (0,0,0) ∈ observation rival times ∧
    (0,2,0) ∉ observation reference times ∧ (0,2,0) ∈ observation rival times := by
  norm_num [reference_reports,rival_reports]

/-- All hypotheses on the two forces in `Split.germ_iff` hold.
The resting launch returns at one sampled time and misses the other. -/
theorem sharp :
    Split reference (quadratic reference) reference 0 ∧
    AnalyticOnNhd ℝ reference univ ∧ reference 0 = 0 ∧
    Complete rival ∧ AnalyticOnNhd ℝ rival univ ∧ Work rival potential ∧
    0 < π ∧ π < 2*π ∧ SameGerm reference rival times times 0 ∧
    rival_complete.atTime (2*π) (0,0) = (0,0) ∧
    rival_complete.atTime π (0,0) = (2,0) ∧
    reference_split.complete.atTime π ≠ rival_complete.atTime π ∧
    observation reference times ≠ observation rival times := by
  refine ⟨reference_split,reference_analytic,map_zero _,rival_complete,rival_analytic,rival_work,
    pi_pos,by linarith [pi_pos],(same_germ_iff 0).mpr zero_ne_one,rival_two_pi 0 0,
    by simp [rival_pi],?_,?_⟩
  · intro he
    have h := congrFun he (0,0)
    rw [reference_samples (by simp [times]),rival_pi] at h
    norm_num at h
  · intro he
    exact zero_budget.2.2.1 (he.symm ▸ zero_budget.2.2.2)

assert_kernel_only reports
assert_kernel_only reference_reports
assert_kernel_only rival_reports
assert_kernel_only same_germ_iff
assert_kernel_only zero_budget
assert_kernel_only sharp

end TetraStereo.Engine.RingSaddle.Passage.Refocus.Shifted
end
