import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMatchAxis
import TetraStereo.Engine.RingRotorRefLinearAlias

/-!
# Static classification of equality at a fixed sampling schedule

The resonant parts may have different frequencies, multiplicities and
eigenbases. Their sampled signs must agree on each nonzero overlap.
The operators need not commute.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P S : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L : Set ℝ} {h : ℝ} {m n : ℕ}

/-- A subspace specified by the two linear maps and the schedule alone. -/
def resonantSpace (A T : X →L[ℝ] X) (L : Set ℝ) :=
  Submodule.span ℝ {d | ∃ k, Resonance A T L d k}

theorem resonance_closure {d : X} {k : ℝ} :
    Resonance A T (closure L) d k ↔ Resonance A T L d k := by
  constructor
  · exact fun r => {r with times := fun t ht => r.times t (subset_closure ht)}
  · intro r
    refine {r with times := fun t ht => ?_}
    exact closure_minimal (s := L) (t := {t : ℝ | Real.sin (k*t) = 0}) (fun u hu => r.times u hu)
      (isClosed_eq (by fun_prop) continuous_const) ht

variable [FiniteDimensional ℝ X]

theorem quiet_eq_resonantSpace (ha : A.toLinearMap.IsSymmetric)
    (hl : h ∈ closure L) (hn : h ≠ 0) (T : X →L[ℝ] X) :
    quiet A T (closure L) = resonantSpace A T L := by
  simp only [quiet_eq_span ha hl hn,resonantSpace,resonance_closure]

/-- Arbitrary resonant orthonormal bases suffice. In particular one can
test a finite overlap matrix even with repeated eigenvalues. -/
theorem Split.basis_iff (r : Split F U A T) (s : Split G V P S)
    (hl : h ∈ closure L) (hn : h ≠ 0)
    (B : OrthonormalBasis (Fin m) ℝ (quiet A T (closure L))) (k : Fin m → ℝ)
    (u : ∀ i, Resonance A T (closure L) (B i : X) (k i))
    (D : OrthonormalBasis (Fin n) ℝ (quiet P S (closure L))) (j : Fin n → ℝ)
    (w : ∀ l, Resonance P S (closure L) (D l : X) (j l)) :
    observation F L = observation G L ↔
      quiet A T (closure L) = quiet P S (closure L) ∧
      F - (A : X → X) = G - (P : X → X) ∧
      (∀ x, A x - P x ∈ quiet A T (closure L)) ∧
      ∀ i l, ⟪(B i : X),(D l : X)⟫_ℝ ≠ 0 → ∀ t ∈ L, Real.cos (k i*t) = Real.cos (j l*t) := by
  constructor
  · intro he
    refine ⟨r.quiet_eq_of_observation s he,residual_global r s hl hn hl hn he,
      fun x => ?_,fun i l => r.overlap s he (u i) (w l)⟩
    have eq := r.hidden s.work he x
    rwa [difference_linear r s hl hn hl hn he x,ContinuousLinearMap.sub_apply] at eq
  · rintro ⟨hw,hr,ha,hs⟩
    have hg (x : X) : F x - G x ∈ quiet A T (closure L) := by
      have eq := congrFun hr x
      simp only [Pi.sub_apply] at eq
      rw [sub_eq_sub_iff_sub_eq_sub.mp eq]
      exact ha x
    apply (r.phase_iff s.complete s.regular s.work).mpr
    intro t ht
    have read (i : Fin m) :
        Reads F (B i : X) t (Real.cos (k i*t)) ∧ Reads G (B i : X) t (Real.cos (k i*t)) := by
      refine ⟨(r.axis _ _ (u i)).reads ((u i).times t (subset_closure ht)),?_⟩
      apply reads_of_basis D (by rw [← hw]; exact (B i).property)
      intro l he
      rw [hs i l he t ht]
      exact (s.axis _ _ (w l)).reads ((w l).times t (subset_closure ht))
    funext z
    have mf := r.complete.run z
    have mg := s.complete.run z
    have same := r.same_outside hl hn hg mf mg
      (by simp [r.complete.start,s.complete.start]) (by simp [r.complete.start,s.complete.start]) t
    apply Prod.ext
    · apply eq_of_basis_readings B same.1
      intro i
      rw [(read i).1 _ _ mf,(read i).2 _ _ mg,r.complete.start,s.complete.start]
    · apply eq_of_basis_readings B same.2
      intro i
      rw [(read i).1.velocity mf,(read i).2.velocity mg,r.complete.start,s.complete.start]

theorem Split.match_iff (r : Split F U A T) (s : Split G V P S)
    (hl : h ∈ closure L) (hn : h ≠ 0) :
    observation F L = observation G L ↔
      quiet A T (closure L) = quiet P S (closure L) ∧
      F - (A : X → X) = G - (P : X → X) ∧
      (∀ x, A x - P x ∈ quiet A T (closure L)) ∧
      ∀ d k e j, Resonance A T (closure L) d k → Resonance P S (closure L) e j →
        ⟪d,e⟫_ℝ ≠ 0 → ∀ t ∈ L, Real.cos (k*t) = Real.cos (j*t) := by
  obtain ⟨m,B,k,u⟩ := quiet_basis r.symm hl hn T
  obtain ⟨n,D,j,w⟩ := quiet_basis s.symm hl hn S
  have test := r.basis_iff s hl hn B k u D j w
  constructor
  · intro he
    obtain ⟨hw,hr,ha,_⟩ := test.mp he
    exact ⟨hw,hr,ha,fun _ _ _ _ => r.overlap s he⟩
  · rintro ⟨hw,hr,ha,hs⟩
    exact test.mpr ⟨hw,hr,ha,fun i l => hs _ _ _ _ (u i) (w l)⟩

/-- No trajectories or time evolution occur on the right side. -/
theorem Split.spectral_iff (r : Split F U A T) (s : Split G V P S)
    (hl : h ∈ closure L) (hn : h ≠ 0) :
    observation F L = observation G L ↔
      resonantSpace A T L = resonantSpace P S L ∧
      F - (A : X → X) = G - (P : X → X) ∧
      (∀ x, A x - P x ∈ resonantSpace A T L) ∧
      ∀ d k e j, Resonance A T L d k → Resonance P S L e j →
        ⟪d,e⟫_ℝ ≠ 0 → ∀ t ∈ L, Real.cos (k*t) = Real.cos (j*t) := by
  simp only [r.match_iff s hl hn,quiet_eq_resonantSpace r.symm hl hn,
    quiet_eq_resonantSpace s.symm hl hn,resonance_closure]

assert_kernel_only resonantSpace
assert_kernel_only resonance_closure
assert_kernel_only quiet_eq_resonantSpace
assert_kernel_only Split.basis_iff
assert_kernel_only Split.match_iff
assert_kernel_only Split.spectral_iff

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
