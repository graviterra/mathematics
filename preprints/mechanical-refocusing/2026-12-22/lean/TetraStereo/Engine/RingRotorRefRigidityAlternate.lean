import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigidityProfiles

/-! # Physical sharpness witnesses at fixed positive effective weights -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Physical

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

open Endpoint Refocus Transport Modal

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {h : ℝ} {r n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {u : ι → σ → ℝ} {w : ι → ℝ}
    {D : (σ → ℝ) →ₗ[ℝ] X} {y : ι → Y}

variable {a : ι} {d : ℕ}

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem exists_pair (J : ι → X →L[ℝ] Y) (hw : ∀ i, 0 < w i) (a : ι) (d : ℕ) :
    Nonempty (Pair J w a d) := by
  classical
  obtain ⟨b,c,hb,hc,cb,cc,box,lo,hi,_⟩ :=
    no_better 1 2 0 (1/((d:ℝ)+1)+1) 1 d zero_le_one (by norm_num) one_pos (by linarith)
  let A := fun _ : ι => b
  let B := fun i : ι => if i = a then c else b
  have pb (t) (ht : t ∈ b.s) : 0 < t := one_pos.trans_le (box t (Finset.mem_union_left _ ht))
  have pc (t) (ht : t ∈ c.s) : 0 < t := one_pos.trans_le (box t (Finset.mem_union_right _ ht))
  obtain ⟨e,he,we,se,me⟩ := realize J hw A (fun _ => pb) (fun _ => hb)
  obtain ⟨f,hf,wf,sf,mf⟩ := realize J hw B
    (by intro i; unfold B; split <;> assumption)
    (by intro i; unfold B; split <;> assumption)
  refine ⟨⟨_,_,e,f,he,hf,we,wf,?_,fun i => ⟨se i,sf i⟩,?_,?_,?_⟩⟩
  · intro i
    refine ⟨cb,?_⟩
    unfold B
    split <;> omega
  · intro i hi
    refine ⟨by simp [A,B,hi],fun j => ?_⟩
    rw [me,mf]
    simp [A,B,hi]
  · intro i j hj
    rw [me,mf]
    by_cases ea : i = a
    · simpa [A,B,ea] using (sub_eq_zero.mp (lo j hj)).symm
    · simp [A,B,ea]
  · rw [me,mf]
    simpa [A,B] using sub_pos.mp hi

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem Pair.different (p : Pair J w a d) : ¬ Same p.I p.e p.K p.f := by
  intro same
  apply p.high.ne
  unfold mom ScaleMoments.moment
  rw [← same.1]
  exact Finset.sum_congr rfl fun t ht => congrArg (· * t^(d+1)) (same.2 _ _ ht)

assert_kernel_only exists_pair
assert_kernel_only Pair.different

end TetraStereo.Engine.RingSaddle.Passage.Multi.Physical
end
