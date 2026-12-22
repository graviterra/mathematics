import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGermReturn
import TetraStereo.Engine.RingRotorRefMatchSigns

/-!
# Local survey, labelled phase, and static data are equivalent
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

variable {a j t : ℝ}


/-- One time only. The rival need not share the equilibrium. -/
theorem Refocus.Split.single_germ (r : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ) (hv : Work G V)
    (hf : F x = 0) :
    SameGerm F G {h} {h} x ↔ r.complete.atTime h = hg.atTime h := by
  rw [← show observation F {h} = observation G {h} ↔
      r.complete.atTime h = hg.atTime h by
    simpa using r.phase_iff (L := {h}) hg ag.contDiff hv,
    r.germ_iff hg af ag hv hf]
  refine ⟨fun he => ⟨he,?_⟩,And.left⟩
  rintro t (rfl : t = h)
  exact (at_rest_iff hg ag.contDiff).mp (he.self_of_nhds.mp
    ((at_rest_iff r.complete r.regular).mpr (by rw [still r.complete r.regular hf])))

theorem Refocus.Split.germ_static {P S : X →L[ℝ] X}
    (r : Split F U A T) (s : Split G V P S)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hf : F x = 0) (hy : G x = 0) (ht : h ∈ closure L) (hn : h ≠ 0) :
    SameGerm F G L L x ↔ spectralData F A T L = spectralData G P S L := by
  rw [r.shared_germ s.complete af ag s.work hf hy,
    ← r.generated_iff s.complete s.regular s.work,r.spectralData_iff s ht hn]

assert_kernel_only Refocus.Split.single_germ
assert_kernel_only Refocus.Split.germ_static

end TetraStereo.Engine.RingSaddle.Passage
end
