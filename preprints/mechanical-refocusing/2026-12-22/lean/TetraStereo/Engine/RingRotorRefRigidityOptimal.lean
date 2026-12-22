import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigidityRates
import TetraStereo.Engine.RingRotorRefWitnessSpatial
import TetraStereo.Engine.RingRotorRefMixedRateNetwork

/-! # Sharp detection and stable mixed readings at the same prescribed return -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

open Multi Multi.Physical Multi.Modal

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  (B : Network Ω ι) {w : ι → ℝ} {h : ℝ}

def Attained (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (w : ι → ℝ) (a : ι) (h : ℝ) (d r s N : ℕ) : Prop :=
  ∃ p : Pair (B.edge Y) w a d,
    (∀ i, (p.I i).card ≤ r ∧ (p.K i).card ≤ s) ∧
    near p.I p.e 0 = linearBonds (B.edge Y) w ∧ near p.K p.f 0 = linearBonds (B.edge Y) w ∧
    (∀ t : ℝ, 0 ≤ t → ∀ j < N,
      iteratedFDeriv ℝ j ((launch p.I p.e).atTime t) 0 =
      iteratedFDeriv ℝ j ((launch p.K p.f).atTime t) 0) ∧
    (¬ Measured {h} (N-1) p.I p.e p.K p.f 0 0 zero_symm zero_symm) ∧
    observation (field p.I p.e 0) {h} ≠ observation (field p.K p.f 0) {h}

variable (Y) [Nontrivial Y]
omit [DecidableEq ι] in
theorem attain (hw : ∀ i, 0 < w i) (rank : PairRank (profiles (degree Ω) B.vec w))
    (a : ι) (hh : 0 < h) {d r s N : ℕ}
    (cap : (d+2)/2 ≤ r) (other : (d+3)/2 ≤ s) (order : N = 2*d+5) :
    B.Attained Y w a h d r s N := by
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  have fr := B.edge_frame (norm_smul_inv_norm (𝕜 := ℝ) hy)
  obtain ⟨p⟩ := exists_pair (B.edge Y) hw a d
  refine ⟨p,fun i => ⟨(p.cap i).1.trans cap,(p.cap i).2.trans other⟩,
    p.matrix.1,p.matrix.2,fun t ht j hj => p.hidden ht j (by omega),?_,
    p.separates fr rank (mem_singleton h) hh.ne'⟩
  rw [show N-1 = 2*d+4 by omega]
  exact p.detect fr rank (mem_singleton h) hh.ne'

/-- One choice of effective stiffnesses works simultaneously for all
caps and marked edges. Only internal modes enter the stability measurements. -/
theorem optimal [Nonempty Ω] (connected : B.Joined Finset.univ) (hh : 0 < h) :
    ∃ w, (∀ i, 0 < w i) ∧ PairRank (profiles (degree Ω) B.vec w) ∧ B.Refocus Y w h ∧
      (∀ (a : ι) (r : ℕ), 1 ≤ r →
        B.Attained Y w a h (2*r-2) r r (4*r+1) ∧
        B.Attained Y w a h (2*r-1) r (r+1) (4*r+3)) ∧
      ∃ (ρ : Multi.Modal.Resonance B.vec w h) (y : Y)
          (S C : {i // i ≠ ρ.z} → ℝ → ℝ),
        ‖y‖ = 1 ∧ (∀ i, S i h = 0 ∧ C i h = 1) ∧
        ∀ (r : ℕ) (R M m : ℝ), 1 ≤ r → 0 ≤ R → 0 ≤ M → 0 < m →
          Rates (linearBonds (B.edge Y) w) (B.edge Y) (MixedRate.launch (injectAxis y) ρ)
            S C r h R M m := by
  obtain ⟨w,hw,rank,⟨ρ⟩,phase⟩ := B.prescribed connected hh
  refine ⟨w,hw,rank,phase Y,?_,?_⟩
  · intro a r hr
    constructor <;> exact B.attain Y hw rank a hh (by omega) (by omega) (by omega)
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  have hunit := norm_smul_inv_norm (𝕜 := ℝ) hy
  obtain ⟨S,C,μ,d,ax,wave,ret⟩ := MixedRate.resonant_waves (B.edge_frame hunit) ρ hh
  exact ⟨ρ,_,S,C,hunit,ret,fun _ _ _ _ hr hR hM hm => rates ax wave hr hh hR hM hm⟩

assert_kernel_only Attained
assert_kernel_only attain
assert_kernel_only optimal

end TetraStereo.Engine.RingSaddle.Passage.Network
end
