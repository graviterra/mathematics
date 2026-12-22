import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphBipartite

/-! # Physical network theorems for arbitrary masses and common or unrelated schedules -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Refocus Generic MeasureTheory
open scoped Topology InnerProductSpace

variable {Ω ι : Type}
namespace Network

variable [DecidableEq Ω] (B : Network Ω ι)
  (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [Fintype Ω]

variable [Fintype ι] {L : Set ℝ} {h τ : ℝ} {p : ι → Stretch}

theorem duration (he : B.Linked) (hb : B.Sided) (ha : ∃ i, 0 < (p i).rest)
    (hl : h ∈ L) (hn : h ≠ 0) (hp : 0 < τ) (g : SpringRange.grid L τ) :
    ∃ R : ℝ, (∀ b, (SpringRange.lattice τ b ∩ Iic R).Finite) ∧
      (Graph.Rival (B.edge Y) p L ↔ Graph.Feasible (B.edge Y) p L
        (fun b => SpringRange.lattice τ b ∩ Iic R)) :=
  Graph.finite_criterion (B.masses Y hb he) ha hl hn hp g

variable (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NoAtoms (μ i)]

theorem active (he : B.Linked) :
    ∀ᵐ k ∂Measure.pi μ, ∀ p : ι → Stretch, (∀ i, (p i).k = k i) → (∃ i, 0 < (p i).rest) →
      ∀ (L : Set ℝ) (h : ℝ), h ∈ closure L → h ≠ 0 →
      quiet (Stretch.stiffness (B.edge Y) p) (Stretch.test (B.edge Y) p) (closure L) = ⊥ ∧
      ∀ (G : Pos Ω Y → Pos Ω Y) (V : Pos Ω Y → ℝ) (M : Set ℝ), Work G V →
        observation (Stretch.force (B.edge Y) p) L = observation G M →
          Stretch.force (B.edge Y) p = G :=
  Generic.active (B.slices Y) μ (B.linked he)

theorem noncomplete (he : B.Linked) {u v : Ω}
    (gap : ∀ i, B.s u i = 0 ∨ B.s v i = 0)
    (su : ∃ i, B.s u i ≠ 0) (sv : ∃ i, B.s v i ≠ 0) :
    ∀ᵐ k ∂Measure.pi μ, ∀ p : ι → Stretch, (∀ i, (p i).k = k i) →
    ∀ (L M : Set ℝ) (h : ℝ), h ∈ closure L → h ≠ 0 →
    ∀ (g : ι → Y → Y) (V : Pos Ω Y → ℝ), Work (assembled (B.edge Y) g) V →
      observation (Stretch.force (B.edge Y) p) L = observation (assembled (B.edge Y) g) M →
      ∀ i z, (p i).pull z - g i z = (p i).pull 0 - g i 0 :=
  Generic.noncomplete (B.slices Y) μ (B.linked he) (B.incidence Y) (u := u) (v := v)
    gap (B.axis u) (B.axis v) su sv

assert_kernel_only duration
assert_kernel_only active
assert_kernel_only noncomplete
end Network
end TetraStereo.Engine.RingSaddle.Passage
end
