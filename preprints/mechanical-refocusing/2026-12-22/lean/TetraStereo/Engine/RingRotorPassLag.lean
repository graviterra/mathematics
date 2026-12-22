import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassLimit
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# When a pooled family of endpoint pairs forces the potential
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {x : X} {L : Set ℝ}

/-- Integer combinations of allowed durations are dense. -/
def Rich (L : Set ℝ) := Dense (AddSubgroup.closure L : Set ℝ)

theorem pair {a b : ℝ} : Rich {a,b} ↔ Irrational (a/b) :=
  dense_addSubgroupClosure_pair_iff

theorem Rich.mono {M : Set ℝ} (h : Rich L) (hl : L ⊆ M) : Rich M :=
  Dense.mono (show (AddSubgroup.closure L : Set ℝ) ⊆ AddSubgroup.closure M
    from AddSubgroup.closure_mono hl) h

theorem frozen {f : ℝ → ℝ} (hc : Continuous f) (hl : Rich L)
    (hs : ∀ t h, h ∈ L → f (t+h) = f t) (t : ℝ) : f t = f 0 := by
  have h : (AddSubgroup.closure L : Set ℝ) ⊆ {s | f s = f 0} := by
    intro s h
    have hp : ∀ t, f (t+s) = f t := by
      apply AddSubgroup.closure_induction (p := fun u _ => ∀ t, f (t+u) = f t)
        (fun a ha x => hs x a ha) (by simp) _ _ h
      · intro a b _ _ ha hb x
        rw [← add_assoc,hb,ha]
      · intro a _ ha x
        simpa using (ha (x + -a)).symm
    simpa using hp 0
  exact (closure_minimal h (isClosed_eq hc continuous_const)) (hl t)


/-- For every launch direction we can follow one whole orbit.
All segments of the allowed lengths appear in the reference table.
No access to the correspondence between successive segments is needed. -/
def Covers (S : Spectrum X) (L : Set ℝ) : Prop :=
  ∀ x u : X, ∃ q : ℝ → X, q 0 = x ∧ HasDerivAt q u 0 ∧ Continuous q ∧
    ∀ t h, h ∈ L → Edge S (q t) (q (t+h))

/-- Values invariant across the observed pairs can only differ by
a single additive constant. -/
theorem Covers.gradient (h : Covers S L) (hl : Rich L)
    (hd : Differentiable ℝ U) (he : ∀ x y, Edge S x y → U y = U x) (x : X) :
    fderiv ℝ U x = 0 := by
  ext u
  obtain ⟨q,hq,dq,cq,hs⟩ := h x u
  have hi : U ∘ q = fun _ => U x := by
    funext t
    have hf := frozen (hd.continuous.comp cq) hl
      (fun s l hx => he _ _ (hs s l hx)) t
    simpa only [Function.comp_apply,hq] using hf
  have hh := (hd (q 0)).hasFDerivAt.comp_hasDerivAt 0 dq
  rw [hq,hi] at hh
  exact hh.unique (hasDerivAt_const 0 (U x))

theorem Covers.unique (h : Covers S L) (hl : Rich L)
    (hd : Differentiable ℝ U) (he : ∀ x y, Edge S x y → U y = U x) (x y : X) :
    U y = U x :=
  is_const_of_fderiv_eq_zero hd (h.gradient hl hd he) y x


assert_kernel_only pair
assert_kernel_only Rich.mono
assert_kernel_only frozen
assert_kernel_only Covers.gradient
assert_kernel_only Covers.unique

end TetraStereo.Engine.RingSaddle.Passage
end
