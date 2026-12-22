import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefIsolate

/-!
# One anchor on a single cycle fixes every edge force law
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
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ι] {J : ι → X →L[ℝ] Y} {a i : ι} {k : ι → ℝ} {T : X →L[ℝ] X}
    {W : Submodule ℝ X} {z : Y}

variable {f₁ f₂ g : ι → Y → Y}

/-- A competing force need not have the reference functional form,
analyticity, completeness, positivity, or the same schedule. -/
theorem SingleLoop.centered (l : SingleLoop J a)
    (r : Split (assembled J f₁) U (linearBonds J k) T) (hk : ∀ i, k i ≠ 0)
    (ha : ∀ z, T z = 0 → J a z = 0)
    (hv : Work (assembled J f₂) V)
    (hl : h ∈ closure L) (hn : h ≠ 0)
    (ho : observation (assembled J f₁) L = observation (assembled J f₂) M)
    (i : ι) (y : Y) : f₁ i y - f₂ i y = f₁ i 0 - f₂ i 0 :=
  l.rigid (r.hidden hv ho) (fun z hz => ha z (quiet_dark hl hn hz)) quiet_invariant hk i y

theorem SingleLoop.edge_laws (l : SingleLoop J a)
    (r : Split (assembled J f₁) U (linearBonds J k) T) (hk : ∀ i, k i ≠ 0)
    (ha : ∀ z, T z = 0 → J a z = 0) (hz : ∀ i, f₁ i 0 = f₂ i 0)
    (hv : Work (assembled J f₂) V) (hl : h ∈ closure L) (hn : h ≠ 0)
    (ho : observation (assembled J f₁) L = observation (assembled J f₂) M) :
    f₁ = f₂ := by
  funext i y
  exact sub_eq_zero.mp ((l.centered r hk ha hv hl hn ho i y).trans (sub_eq_zero.mpr (hz i)))

/-- The same result is an equivalence on a shared schedule. -/
theorem SingleLoop.edge_iff (l : SingleLoop J a)
    (r : Split (assembled J f₁) U (linearBonds J k) T) (hk : ∀ i, k i ≠ 0)
    (ha : ∀ z, T z = 0 → J a z = 0) (hz : ∀ i, f₁ i 0 = f₂ i 0)
    (hv : Work (assembled J f₂) V) (hl : h ∈ closure L) (hn : h ≠ 0) :
    observation (assembled J f₁) L = observation (assembled J f₂) L ↔ f₁ = f₂ :=
  ⟨l.edge_laws r hk ha hz hv hl hn,fun he => by rw [he]⟩

assert_kernel_only SingleLoop.centered
assert_kernel_only SingleLoop.edge_laws
assert_kernel_only SingleLoop.edge_iff

end TetraStereo.Engine.RingSaddle.Passage
end
