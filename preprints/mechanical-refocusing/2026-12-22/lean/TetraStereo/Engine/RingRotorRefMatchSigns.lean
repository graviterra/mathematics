import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMatch

/-!
# A single subspace records the signs at every lag

Among resonant directions, those which ever change sign all change
sign at the same times. Their span replaces the overlap test, including
for infinite schedules with no distinguished generator.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P S : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L : Set ℝ} {h k j : ℝ} {d e : X}

def changesSign (L : Set ℝ) (k : ℝ) := ∃ t ∈ L, Real.cos (k*t) = -1

/-- Span of the common resonances that reverse at least once. -/
def flipSpace (A T : X →L[ℝ] X) (L : Set ℝ) :=
  Submodule.span ℝ {d | ∃ k, Resonance A T L d k ∧ changesSign L k}

theorem flipSpace_le : flipSpace A T L ≤ resonantSpace A T L := by
  refine Submodule.span_le.mpr ?_
  rintro d ⟨k,u,_⟩
  exact Submodule.subset_span ⟨k,u⟩

theorem Resonance.perp_flipSpace (u : Resonance A T L d k)
    (ha : A.toLinearMap.IsSymmetric) (hf : ¬ changesSign L k) :
    d ∈ (flipSpace A T L)ᗮ := by
  have sub : flipSpace A T L ≤ LinearMap.ker (innerSL ℝ d).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro e ⟨j,w,hw⟩
    change ⟪d,e⟫_ℝ = 0
    by_contra hne
    have eq : ⟪A d,e⟫_ℝ = ⟪d,A e⟫_ℝ := ha _ _
    rw [u.mode,w.mode,real_inner_smul_left,real_inner_smul_right] at eq
    have sq := mul_right_cancel₀ hne eq
    have : k = j := by nlinarith [u.positive,w.positive]
    exact hf (this.symm ▸ hw)
  intro e he
  rw [real_inner_comm]
  exact sub he

theorem Resonance.share_flip (u : Resonance A T L d k) (w : Resonance P S L e j)
    (ha : P.toLinearMap.IsSymmetric) (hw : flipSpace A T L ≤ flipSpace P S L)
    (hne : ⟪d,e⟫_ℝ ≠ 0) (hf : changesSign L k) : changesSign L j := by
  by_contra hn
  exact hne (w.perp_flipSpace ha hn d (hw (Submodule.subset_span ⟨k,u,hf⟩)))

variable [FiniteDimensional ℝ X]

/-- Parity synchronizes across the two models, without a common eigenbasis. -/
theorem Split.same_signs (s : Split G V P S)
    (u : Resonance A T L d k) (w : Resonance P S L e j)
    (hf : changesSign L k ↔ changesSign L j) :
    ∀ t ∈ L, Real.cos (k*t) = Real.cos (j*t) := by
  by_cases flip : changesSign L k
  · obtain ⟨v,hv,fv⟩ := hf.mp flip
    obtain ⟨a,ha,fa⟩ := flip
    have parity (t : ℝ) (ht : t ∈ L) :=
      parity_link s.complete (s.axis _ _ w) (w.times a ha) (w.times t ht)
        u.positive (u.times a ha) fa (u.times t ht)
    have neg : Real.cos (j*a) = -1 :=
      ((parity v hv).resolve_left (fun p => by linarith [p.2])).2
    intro t ht
    exact ((parity t ht).resolve_left (fun p => by linarith [p.1])).1.symm
  · intro t ht
    have x := (Real.sin_eq_zero_iff_cos_eq.mp (u.times t ht)).resolve_right
      (fun p => flip ⟨t,ht,p⟩)
    have y := (Real.sin_eq_zero_iff_cos_eq.mp (w.times t ht)).resolve_right
      (fun p => flip (hf.mpr ⟨t,ht,p⟩))
    exact x.trans y.symm

theorem Split.flipSpace_le_of_observation (r : Split F U A T) (s : Split G V P S)
    (hl : h ∈ closure L) (hn : h ≠ 0) (he : observation F L = observation G L) :
    flipSpace A T L ≤ flipSpace P S L := by
  obtain ⟨n,D,j,w⟩ := quiet_basis s.symm hl hn S
  refine Submodule.span_le.mpr ?_
  rintro d ⟨k,u,t,ht,hf⟩
  have a := resonance_closure.mpr u
  let W := quiet P S (closure L)
  let z : W := ⟨d,r.quiet_le_of_observation s he a.mem⟩
  have eq : ∑ i, ⟪D i,z⟫_ℝ • (D i : X) = d := by
    simpa only [map_sum,map_smul] using congrArg W.subtype (D.sum_repr' z)
  rw [← eq]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hz : ⟪d,(D i : X)⟫_ℝ = 0
  · have zero : ⟪D i,z⟫_ℝ = 0 := (real_inner_comm d (D i : X)).trans hz
    simp [zero]
  · have sign := r.overlap s he a (w i) hz t ht
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j i,resonance_closure.mp (w i),t,ht,sign.symm.trans hf⟩)

/-- The spaces and the restrictions of the force determine the entire
observation. No matching of frequency lists or eigenvectors is required. -/
theorem Split.spaces_iff (r : Split F U A T) (s : Split G V P S)
    (hl : h ∈ closure L) (hn : h ≠ 0) :
    observation F L = observation G L ↔
      resonantSpace A T L = resonantSpace P S L ∧
      flipSpace A T L = flipSpace P S L ∧
      F - (A : X → X) = G - (P : X → X) ∧
      ∀ x, A x - P x ∈ resonantSpace A T L := by
  constructor
  · intro he
    obtain ⟨hw,hr,ha,_⟩ := (r.spectral_iff s hl hn).mp he
    exact ⟨hw,le_antisymm (r.flipSpace_le_of_observation s hl hn he)
      (s.flipSpace_le_of_observation r hl hn he.symm),hr,ha⟩
  · rintro ⟨hw,hf,hr,ha⟩
    refine (r.spectral_iff s hl hn).mpr ⟨hw,hr,ha,?_⟩
    intro d k e j u w hne
    exact s.same_signs u w ⟨u.share_flip w s.symm hf.le hne,
      w.share_flip u r.symm hf.ge (by rwa [real_inner_comm])⟩

/-- A complete invariant consisting of two nested subspaces and a
single function on the ambient space. -/
def spectralData (F : X → X) (A T : X →L[ℝ] X) (L : Set ℝ) :=
  (resonantSpace A T L,flipSpace A T L,outside (resonantSpace A T L) ∘ F)

theorem Split.spectralData_iff (r : Split F U A T) (s : Split G V P S)
    (hl : h ∈ closure L) (hn : h ≠ 0) :
    observation F L = observation G L ↔ spectralData F A T L = spectralData G P S L := by
  simp only [spectralData,Prod.mk.injEq]
  constructor
  · intro he
    obtain ⟨hw,hf,_⟩ := (r.spaces_iff s hl hn).mp he
    refine ⟨hw,hf,?_⟩
    rw [← hw,← quiet_eq_resonantSpace r.symm hl hn]
    exact funext fun x => outside_eq.mpr (r.hidden s.work he x)
  · rintro ⟨hw,hf,eq⟩
    rw [← hw] at eq
    have hfg (x : X) : F x - G x ∈ resonantSpace A T L := outside_eq.mp (congrFun eq x)
    have hgf (x : X) : G x - F x ∈ resonantSpace P S L := by
      rw [← hw,← neg_sub]
      exact Submodule.neg_mem _ (hfg x)
    have hr := same_nonlinearity r s hl hn hl hn
      (by rw [quiet_eq_resonantSpace r.symm hl hn]; exact hfg)
      (by rw [quiet_eq_resonantSpace s.symm hl hn]; exact hgf)
    refine (r.spaces_iff s hl hn).mpr ⟨hw,hf,funext hr,fun x => ?_⟩
    rw [← sub_eq_sub_iff_sub_eq_sub.mp (hr x)]
    exact hfg x

assert_kernel_only changesSign
assert_kernel_only flipSpace
assert_kernel_only flipSpace_le
assert_kernel_only Resonance.perp_flipSpace
assert_kernel_only Resonance.share_flip
assert_kernel_only Split.same_signs
assert_kernel_only Split.flipSpace_le_of_observation
assert_kernel_only Split.spaces_iff
assert_kernel_only spectralData
assert_kernel_only Split.spectralData_iff

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
