import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphBlank

/-! # Almost-sure recovery on all schedules for arbitrary independent atomless laws -/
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
variable {p : ι → Stretch} {Ω : Type}
variable {C : ι → Y →L[ℝ] Y}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ι → E} {k : ι → ℝ} {x y : X} {a b : ℝ}

namespace Generic
open MeasureTheory

variable (S : Slices d J) (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NoAtoms (μ i)]

include S in
theorem active (hc : Connected d) :
    ∀ᵐ k ∂Measure.pi μ, ∀ p : ι → Stretch,
      (∀ i, (p i).k = k i) → (∃ i, 0 < (p i).rest) →
      ∀ (L : Set ℝ) (h : ℝ), h ∈ closure L → h ≠ 0 →
      quiet (Stretch.stiffness J p) (Stretch.test J p) (closure L) = ⊥ ∧
      ∀ (G : X → X) (V : X → ℝ) (M : Set ℝ), Work G V →
        observation (Stretch.force J p) L = observation G M → Stretch.force J p = G := by
  filter_upwards [visible d μ hc] with k hk
  rintro p he ⟨i,hi⟩ L h hl hn
  have q : quiet (Stretch.stiffness J p) (Stretch.test J p) (closure L) = ⊥ := by
    rw [Stretch.stiffness,funext he]
    exact S.active hk hl hn (i := i) (fun z hz => (Stretch.test_iff _ p z).mp hz i hi)
  refine ⟨q,?_⟩
  intro G V M hw ho
  funext x
  have hq := (Stretch.split J p).hidden hw ho x
  rw [q] at hq
  exact sub_eq_zero.mp hq

include S in
/-- Missing pair. The vectors α and β are the mass-weighted site basis vectors.
Only their incidences with the edge directions are needed. -/
theorem noncomplete (hc : Connected d) (B : Incidence Ω J) {u v : Ω}
    (gap : ∀ i, B.s u i = 0 ∨ B.s v i = 0) {α β : E}
    (hu : ∀ i, ⟪α,d i⟫_ℝ = B.s u i) (hv : ∀ i, ⟪β,d i⟫_ℝ = B.s v i)
    (su : ∃ i, B.s u i ≠ 0) (sv : ∃ i, B.s v i ≠ 0) :
    ∀ᵐ k ∂Measure.pi μ, ∀ p : ι → Stretch, (∀ i, (p i).k = k i) →
    ∀ (L M : Set ℝ) (h : ℝ), h ∈ closure L → h ≠ 0 →
    ∀ (g : ι → Y → Y) (V : X → ℝ), Work (assembled J g) V →
      observation (Stretch.force J p) L = observation (assembled J g) M →
      ∀ i z, (p i).pull z - g i z = (p i).pull 0 - g i 0 := by
  have a : ∃ i, ⟪α,d i⟫_ℝ ≠ 0 := by simpa only [hu] using su
  have b : ∃ i, ⟪β,d i⟫_ℝ ≠ 0 := by simpa only [hv] using sv
  filter_upwards [test d μ hc a,test d μ hc b,separated d μ hc ratios (countable_range _)]
    with k ha hb hs
  intro p he L M h hl hn g V hw ho
  have r := Stretch.split J p
  have q := r.hidden hw ho
  rw [Stretch.stiffness,funext he] at q
  obtain ⟨w,hp,e⟩ := S.single hs hl hn (Stretch.test J p)
  exact missing B gap (fun x hx => S.site ha hu hp.ne' (e x hx))
    (fun x hx => S.site hb hv hp.ne' (e x hx)) r.work hw q

assert_kernel_only active
assert_kernel_only noncomplete
end Generic
end TetraStereo.Engine.RingSaddle.Passage
end
