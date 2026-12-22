import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeNull
import TetraStereo.Engine.RingRotorCensusSpring
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The only surviving directions are common resonances of dark normal modes

The spectral theorem is applied to the invariant subspace of kicks, so that
no condition on multiplicities or on separation of the frequencies is used.
The full linear operator can also have free and unstable modes.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

open Census
variable {a k : ℝ}

/-- A unit direction, invisible to T, with the same resonance at every lag. -/
structure Resonance (A T : X →L[ℝ] X) (L : Set ℝ) (d : X) (k : ℝ) : Prop where
  unit : ⟪d,d⟫_ℝ = 1
  dark : T d = 0
  positive : 0 < k
  mode : A d = (-(k^2)) • d
  times : ∀ t ∈ L, Real.sin (k*t) = 0

theorem project_motion (m : Motion F q v)
    (hp : ∀ x, ⟪d,F x⟫_ℝ = a * ⟪d,x⟫_ℝ) :
    Motion (fun x : ℝ => a*x) (fun t => ⟪d,q t⟫_ℝ) (fun t => ⟪d,v t⟫_ℝ) := by
  constructor
  · intro t
    exact (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (m.position t)
  · intro t
    rw [← hp]
    exact (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (m.velocity t)

theorem Resonance.mem (r : Resonance A T L d k) : d ∈ quiet A T L := by
  let p := Spring.position k 0 1
  let u := Spring.velocity k 0 1
  have m := Spring.motion r.positive.ne' 0 1
  refine ⟨fun t => p t • d,fun t => u t • d,by simp [p,Spring.position],
    by simp [u,Spring.velocity],⟨?_,?_⟩,?_⟩
  · intro t
    exact (m.position t).smul_const d
  · intro t
    rw [map_smul,r.mode,smul_comm,smul_smul]
    exact (m.velocity t).smul_const d
  · intro t ht
    have hs : Real.sin (k*|t|) = 0 := by
      rcases le_total 0 t with hp|hn
      · rw [abs_of_nonneg hp,r.times t ht]
      · rw [abs_of_nonpos hn,mul_neg,Real.sin_neg,r.times t ht,neg_zero]
    simp [p,Spring.position,hs,r.dark]

theorem eigen_resonance (ha : A.toLinearMap.IsSymmetric) (hl : h ∈ L) (hn : h ≠ 0)
    (hd : d ∈ quiet A T L) (hu : ⟪d,d⟫_ℝ = 1) (he : A d = a • d) :
    ∃ k, Resonance A T L d k := by
  have ht := quiet_dark hl hn hd
  obtain ⟨q,v,hq,hv,m,hg⟩ := hd
  have hp (x : X) : ⟪d,A x⟫_ℝ = a * ⟪d,x⟫_ℝ := by
    have s : ⟪A d,x⟫_ℝ = ⟪d,A x⟫_ℝ := ha d x
    rw [← s,he,real_inner_smul_left]
  have mm := project_motion m hp
  have neg : a < 0 := by
    by_contra! na
    have eq := zero_velocity (h := |h|) (k := 0) (fun t _ => mm.position t)
      (fun t _ => mm.velocity t) (fun t _ => by
        rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),neg_zero,zero_mul,← smul_eq_mul,real_inner_smul_right]
        exact mul_nonneg na real_inner_self_nonneg)
      le_rfl (by simpa using Real.pi_pos) (abs_pos.mpr hn).ne'
      (by simp [hq]) (by simp [(hg h hl).1])
    rw [hv,hu] at eq
    exact one_ne_zero eq
  let k := Real.sqrt (-a)
  have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr neg)
  have ea : a = -(k^2) := by rw [show k^2 = -a from Real.sq_sqrt (neg_nonneg.mpr neg.le),neg_neg]
  refine ⟨k,hu,ht,hk,by rw [he,ea],fun t ht' => ?_⟩
  rw [ea] at mm
  have run : Motion (Spring.force k) (fun t => ⟪d,q t⟫_ℝ) (fun t => ⟪d,v t⟫_ℝ) := mm
  have eq := (run.unique (Spring.smooth k) (Spring.motion hk.ne' 0 1)
    (by simp [hq,Spring.position]) (by rw [hv,hu]; simp [Spring.velocity]) |t|).1
  have hs : Real.sin (k*|t|) = 0 := by
    simpa [(hg t ht').1,Spring.position,hk.ne'] using eq.symm
  rcases le_total 0 t with hp'|hn'
  · rwa [abs_of_nonneg hp'] at hs
  · simpa [abs_of_nonpos hn'] using hs

variable [FiniteDimensional ℝ X]

/-- An orthonormal basis for all surviving kicks at once. -/
theorem quiet_basis (ha : A.toLinearMap.IsSymmetric) (hl : h ∈ L) (hn : h ≠ 0)
    (T : X →L[ℝ] X) :
    ∃ (n : ℕ) (B : OrthonormalBasis (Fin n) ℝ (quiet A T L)) (k : Fin n → ℝ),
      ∀ i, Resonance A T L (B i : X) (k i) := by
  let P := quiet A T L
  have inv : ∀ d ∈ P, A.toLinearMap d ∈ P := quiet_invariant
  have sym := ha.restrict_invariant inv
  let n := Module.finrank ℝ P
  let B := sym.eigenvectorBasis (show Module.finrank ℝ P = n from rfl)
  refine ⟨n,B,?_⟩
  apply Classical.axiomOfChoice
  intro i
  exact eigen_resonance ha hl hn (B i).property (B.inner_eq_one i)
    (a := sym.eigenvalues rfl i)
    (congrArg P.subtype (sym.apply_eigenvectorBasis rfl i))

theorem quiet_eq_span (ha : A.toLinearMap.IsSymmetric) (hl : h ∈ L) (hn : h ≠ 0)
    (T : X →L[ℝ] X) :
    quiet A T L = Submodule.span ℝ {d | ∃ k, Resonance A T L d k} := by
  obtain ⟨n,B,k,r⟩ := quiet_basis ha hl hn T
  apply le_antisymm
  · intro x hx
    let P := quiet A T L
    let y : P := ⟨x,hx⟩
    have eq : ∑ i, ⟪B i,y⟫_ℝ • (B i : X) = x := by
      simpa only [map_sum,map_smul] using congrArg P.subtype (B.sum_repr' y)
    rw [← eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (show ∃ a, Resonance A T L (B i : X) a from ⟨k i,r i⟩))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,r'⟩
    exact r'.mem

assert_kernel_only project_motion
assert_kernel_only Resonance.mem
assert_kernel_only eigen_resonance
assert_kernel_only quiet_basis
assert_kernel_only quiet_eq_span

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
