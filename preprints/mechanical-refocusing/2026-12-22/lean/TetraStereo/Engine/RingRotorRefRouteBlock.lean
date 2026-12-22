import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteGram

/-!
# The two spring blocks and their resonant eigenbases

The Boolean index is true on the reversing block, false on the fixed
block. Neither common eigenvectors nor simple frequencies are required.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Endpoint Refocus
open scoped InnerProductSpace Topology

namespace SpringRange
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A T P S D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L : Set ℝ}
  {h t k j : ℝ} {x y z d : X} {E : Submodule ℝ X} {b : Bool}

def block (A T : X →L[ℝ] X) (L : Set ℝ) (b : Bool) : Submodule ℝ X :=
  if b then flipSpace A T L else fixedSpace A T L

def spectrum (L : Set ℝ) (b : Bool) : Set ℝ :=
  {a | ∃ k : ℝ, 0 < k ∧ a = k^2 ∧ (∀ t ∈ L, Real.sin (k*t) = 0) ∧
    (changesSign L k ↔ b = true)}

omit [FiniteDimensional ℝ X] in
theorem block_le : block A T L b ≤ resonantSpace A T L := by
  cases b
  · exact inf_le_left
  · exact flipSpace_le

theorem block_quiet (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) : E ≤ quiet A T L := by
  rw [quiet_eq_span r.symm hl hn,e]
  exact block_le

omit [FiniteDimensional ℝ X] in
theorem flip_invariant (d : X) (hd : d ∈ flipSpace A T L) : A d ∈ flipSpace A T L := by
  have sub : flipSpace A T L ≤ (flipSpace A T L).comap A.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨k,u,f⟩
    change A z ∈ flipSpace A T L
    rw [u.mode]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,u,f⟩)
  exact sub hd

theorem block_invariant (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) (d : X) (hd : d ∈ E) : A d ∈ E := by
  have hm := quiet_invariant _ (block_quiet r hl hn e hd)
  rw [quiet_eq_span r.symm hl hn] at hm
  subst E
  cases b
  · refine ⟨hm,?_⟩
    intro z hz
    have eq : ⟪A z,d⟫_ℝ = ⟪z,A d⟫_ℝ := r.symm _ _
    rw [← eq]
    exact hd.2 _ (flip_invariant z hz)
  · exact flip_invariant d hd

omit [FiniteDimensional ℝ X] in
theorem dichotomy (r : Split F U A T) (e : E = block A T L b)
    (u : Resonance A T L d k) :
    (d ∈ E ∧ (changesSign L k ↔ b = true)) ∨ d ∈ Eᗮ := by
  subst E
  have hr : d ∈ resonantSpace A T L := Submodule.subset_span ⟨k,u⟩
  by_cases f : changesSign L k
  · have m : d ∈ flipSpace A T L := Submodule.subset_span ⟨k,u,f⟩
    cases b
    · exact .inr (fun z hz => (real_inner_comm _ _).trans (hz.2 _ m))
    · exact .inl ⟨m,iff_of_true f rfl⟩
  · have m := u.perp_flipSpace r.symm f
    cases b
    · exact .inl ⟨⟨hr,m⟩,iff_of_false f (by decide)⟩
    · exact .inr m

theorem block_basis (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) :
    ∃ (B : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (f : Fin (Module.finrank ℝ E) → ℝ), (∀ i, f i ∈ spectrum L b) ∧
      ∀ i, A (B i : X) = -(f i) • (B i : X) := by
  have inv : ∀ d ∈ E, A.toLinearMap d ∈ E := block_invariant r hl hn e
  have sym := r.symm.restrict_invariant inv
  let B := sym.eigenvectorBasis rfl
  have rex (i) : ∃ k, Resonance A T L (B i : X) k :=
    eigen_resonance r.symm hl hn (block_quiet r hl hn e (B i).property)
      (B.inner_eq_one i) (a := sym.eigenvalues rfl i)
      (congrArg E.subtype (sym.apply_eigenvectorBasis rfl i))
  choose k u using rex
  refine ⟨B,fun i => (k i)^2,fun i => ?_,fun i => (u i).mode⟩
  have sign := dichotomy r e (u i)
  exact ⟨k i,(u i).positive,rfl,(u i).times,
    (sign.resolve_right fun p => one_ne_zero ((u i).unit.symm.trans (p _ (B i).property))).2⟩

theorem block_eq (r : Split F U A T) (s : Split G V P S) (hl : h ∈ L) (hn : h ≠ 0)
    (he : observation F L = observation G L) (b : Bool) :
    block A T L b = block P S L b := by
  obtain ⟨hw,hf,_⟩ := (r.spaces_iff s (subset_closure hl) hn).mp he
  rw [block,block,fixedSpace,fixedSpace,hw,hf]

assert_kernel_only block
assert_kernel_only spectrum
assert_kernel_only block_le
assert_kernel_only block_quiet
assert_kernel_only flip_invariant
assert_kernel_only block_invariant
assert_kernel_only dichotomy
assert_kernel_only block_basis
assert_kernel_only block_eq

end SpringRange

end TetraStereo.Engine.RingSaddle.Passage
end
