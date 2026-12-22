import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModePhase

/-!
# How a sampled projection constrains every overlapping axis

Moving the initial position along a decoupled axis adds a cosine to the
trajectory. Conversely a projection has a given reading if all nonzero
coefficients in a resonant basis have that reading.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology
open Census

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P S : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {d e x y : X} {h a k j : ℝ} {q v : ℝ → X}

theorem Axis.add_cosine (r : Axis F e j) (m : Motion F q v) :
    Motion F (fun t => q t + Spring.position j 1 0 t • e)
      (fun t => v t + Spring.velocity j 1 0 t • e) := by
  have u := Spring.motion r.positive.ne' 1 0
  constructor
  · intro t
    exact (m.position t).add ((u.position t).smul_const e)
  · intro t
    rw [r.shift,sub_eq_add_neg,← neg_smul,← neg_mul]
    exact (m.velocity t).add ((u.velocity t).smul_const e)

/-- A universal reading sees the cosine of every overlapping axis.
No equilibrium assumption or resonance of the second axis is needed. -/
theorem Axis.cosine_of_reads (r : Axis F e j) (hc : Complete F)
    (p : Reads F d h a) (hne : ⟪d,e⟫_ℝ ≠ 0) : a = Real.cos (j*h) := by
  obtain ⟨q,v,_,_,m⟩ := hc 0 0
  have u := p _ _ (r.add_cosine m)
  simp only [Spring.position,zero_div,zero_mul,one_mul,add_zero,mul_zero,
    Real.cos_zero,one_smul,inner_add_right,real_inner_smul_right,p q v m,mul_add] at u
  exact mul_right_cancel₀ hne (add_left_cancel u).symm

variable {W : Submodule ℝ X} {n : ℕ}

/-- Only nonzero overlaps need to pass the reading test. -/
theorem reads_of_basis (B : OrthonormalBasis (Fin n) ℝ W) (hd : d ∈ W)
    (p : ∀ i, ⟪d,(B i : X)⟫_ℝ ≠ 0 → Reads F (B i : X) h a) :
    Reads F d h a := by
  let z : W := ⟨d,hd⟩
  have eq : ∑ i, ⟪B i,z⟫_ℝ • (B i : X) = d := by
    simpa only [map_sum,map_smul] using congrArg W.subtype (B.sum_repr' z)
  intro q v m
  rw [← eq,sum_inner,sum_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_left]
  by_cases hz : ⟪d,(B i : X)⟫_ℝ = 0
  · have zero : ⟪B i,z⟫_ℝ = 0 := (real_inner_comm d (B i : X)).trans hz
    rw [zero,zero_mul,zero_mul,mul_zero]
  · rw [p i hz q v m,mul_left_comm]

theorem eq_of_basis_readings (B : OrthonormalBasis (Fin n) ℝ W) (hd : x-y ∈ W)
    (p : ∀ i, ⟪(B i : X),x⟫_ℝ = ⟪(B i : X),y⟫_ℝ) : x = y := by
  let z : W := ⟨x-y,hd⟩
  have hz : ∀ i, ⟪B i,z⟫_ℝ = 0 := fun i => by
    change ⟪(B i : X),x-y⟫_ℝ = 0
    rw [inner_sub_right,p,sub_self]
  have eq : (0 : W) = z := by simpa only [hz,zero_smul,Finset.sum_const_zero] using B.sum_repr' z
  exact sub_eq_zero.mp (congrArg W.subtype eq.symm)

variable [FiniteDimensional ℝ X]

theorem Split.quiet_le_of_observation (r : Split F U A T) (s : Split G V P S)
    (he : observation F L = observation G M) :
    quiet A T (closure L) ≤ quiet P S (closure M) := by
  intro d hd
  have hm : d ∈ missed F L := by rw [r.missed_eq]; exact hd
  obtain ⟨H,Q,N,x,hq,eq,rfl⟩ := hm
  have h₁ := s.hidden hq (he.symm.trans eq) x
  have h₂ := s.hidden r.work he.symm x
  simpa only [sub_sub_sub_cancel_left] using (quiet P S (closure M)).sub_mem h₁ h₂

/-- Even competing schedules give the same subspace. -/
theorem Split.quiet_eq_of_observation (r : Split F U A T) (s : Split G V P S)
    (he : observation F L = observation G M) :
    quiet A T (closure L) = quiet P S (closure M) :=
  le_antisymm (r.quiet_le_of_observation s he) (s.quiet_le_of_observation r he.symm)

theorem Split.overlap (r : Split F U A T) (s : Split G V P S)
    (he : observation F L = observation G L)
    (u : Resonance A T (closure L) d k) (w : Resonance P S (closure L) e j)
    (hne : ⟪d,e⟫_ℝ ≠ 0) : ∀ t ∈ L, Real.cos (k*t) = Real.cos (j*t) := by
  intro t ht
  have p := (r.axis _ _ u).lock r.complete (fun t h => u.times t (subset_closure h))
    s.complete s.regular he t ht
  exact (s.axis _ _ w).cosine_of_reads s.complete p hne

assert_kernel_only Axis.add_cosine
assert_kernel_only Axis.cosine_of_reads
assert_kernel_only reads_of_basis
assert_kernel_only eq_of_basis_readings
assert_kernel_only Split.quiet_le_of_observation
assert_kernel_only Split.quiet_eq_of_observation
assert_kernel_only Split.overlap

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
