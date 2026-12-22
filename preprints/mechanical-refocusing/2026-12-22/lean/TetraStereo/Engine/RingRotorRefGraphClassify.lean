import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphComplete
import TetraStereo.Engine.RingRotorRefGraphTwinResult

/-! # The two sharp graph classifications, including all competitors with total potentials -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}

namespace Graph

def Uniform (J : ι → X →L[ℝ] Y) (p : ι → Stretch) : Prop :=
  ∀ q : ι → Stretch, (∀ i, 0 < (q i).rest ↔ 0 < (p i).rest) →
    ∀ (g : ι → Y → Y) (V : X → ℝ), Work (assembled J g) V →
    ∀ (L M : Set ℝ) (h : ℝ), h ∈ closure L → h ≠ 0 →
    observation (Stretch.force J q) L = observation (assembled J g) M →
    ∀ i z, (q i).pull z - g i z = (q i).pull 0 - g i 0

theorem excludes {p q s : ι → Stretch} (hu : Uniform J p)
    (pat : ∀ i, 0 < (q i).rest ↔ 0 < (p i).rest)
    (ho : observation (Stretch.force J q) {1} = observation (Stretch.force J s) {1}) :
    Stretch.force J q = Stretch.force J s := by
  have he := hu q pat (fun i => (s i).pull) _ (Stretch.split J s).work {1} {1} 1 (subset_closure (mem_singleton 1)) one_ne_zero ho
  have eq (i : ι) (z : Y) : (q i).pull z = (s i).pull z := by
    simpa [Stretch.pull_zero,sub_eq_zero] using he i z
  funext x
  simp only [Stretch.force,assembled,eq]

assert_kernel_only Uniform
assert_kernel_only excludes
end Graph

open Graph
variable {Ω : Type} [Fintype Ω] [Nontrivial Y] (Y)

theorem Network.classification (B : Network Ω ι) (all : B.Full) (p : ι → Stretch) :
    Uniform (B.edge Y) p ↔ B.Spans p := by
  constructor
  · intro hu
    by_contra hn
    obtain ⟨q,s,pat,ne,ho⟩ := B.rivals (Y := Y) all p hn one_pos
    exact ne (excludes hu (fun i => (pat i).2.2.2.2.1) ho)
  · intro hs q pat g V hw L M h hl hn ho
    have hc : B.Spans q := fun S e =>
      hs S (fun i hi => e i ((pat i).mpr hi))
    have eq := B.connected_recovery Y hc hl hn hw ho
    classical
    exact Generic.isolate (B.incidence Y) (fun x => by
      change Stretch.force (B.edge Y) q x - _ = Stretch.force (B.edge Y) q 0 - _
      rw [eq,sub_self,sub_self])

open Twin in
theorem Twin.classification {α β : Type} [Fintype α] [Fintype β]
    {c : α → ℝ} {d : β → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (p : α × β → Stretch) (ha : ∃ a, 0 < (p a).rest) :
    Uniform ((net hc hd).edge Y) p ↔ lone p := by
  classical
  constructor
  · intro hu
    by_contra hn
    obtain ⟨q,s,pat,ne,ho⟩ := rivals (Y := Y) hc hd p one_pos ha hn
    exact ne (excludes hu (fun i => (pat i).2.2.2.2.1) ho)
  · intro hs q pat g V hw L M h hl hn ho
    have hq : lone q := by simpa only [lone,pat] using hs
    have hv : ∃ a, 0 < (q a).rest := by simpa only [pat] using ha
    exact recover hc hd q hv hq hl hn hw ho

assert_kernel_only Network.classification
assert_kernel_only Twin.classification
end TetraStereo.Engine.RingSaddle.Passage
end
