import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPlanes
import TetraStereo.Engine.RingRotorRefInterval

/-!
# The exact two-value test for all global force ambiguities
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


/-- Zero belongs to the allowed pair even if the launch site does not
itself occur as a destination. The second value may equal the first. -/
theorem binary_iff (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (x : X) (hb : 0 < B) :
    d ∈ missed F L ↔
      ∃ a : ℝ, ∀ y ∈ cloud F L x B, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a := by
  refine ⟨fun hd => binary_missed r hl hn hd x B,?_⟩
  rintro ⟨a,hv⟩
  rw [one_cloud r ha hl hn x hb]
  apply ((finite_singleton ⟪d,x⟫_ℝ).insert (a + ⟪d,x⟫_ℝ)).subset
  rintro _ ⟨y,hy,rfl⟩
  have e := hv y hy
  rw [inner_sub_right] at e
  exact e.elim (fun h₁ => Or.inr (sub_eq_zero.mp h₁)) (fun h₁ => Or.inl (sub_eq_iff_eq_add.mp h₁))

/-- A single source and one budget suffice to decide whether a
different force is possible under the entire survey. -/
theorem cloud_ambiguity (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (x : X) (hb : 0 < B) :
    ambiguous F L ↔ ∃ d : X, d ≠ 0 ∧
      ∃ a : ℝ, ∀ y ∈ cloud F L x B, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a := by
  rw [ambiguous_iff_missed]
  exact exists_congr fun _ => and_comm.trans (and_congr_right fun _ => binary_iff r ha hl hn x hb)

assert_kernel_only binary_iff
assert_kernel_only cloud_ambiguity

end TetraStereo.Engine.RingSaddle.Passage
end
