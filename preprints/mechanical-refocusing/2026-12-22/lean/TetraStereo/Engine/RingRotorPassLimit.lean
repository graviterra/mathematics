import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassCost
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.FunProp

/-!
# Reversal survives arbitrarily small open endpoint and budget tests
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

variable {X : Type*} {S T : Spectrum X} {U V : X → ℝ} {x y : X} {a : ℝ}


abbrev Ticket (X : Type*) := X × X × ℝ

/-- Keep the endpoints together with a strict upper budget for the
initial kinetic energy. A single witness supplies all three coordinates. -/
def possible (S : Spectrum X) : Set (Ticket X) := {p | ∃ k ∈ S p.1 p.2.1, k < p.2.2}

variable [TopologicalSpace X]

def limit (S : Spectrum X) : Spectrum X :=
  fun x y => {r | (x,y,r) ∈ closure (possible S)}

theorem Edge.limit (e : Edge S x y) : Edge (Passage.limit S) x y := by
  obtain ⟨k,hk⟩ := e
  exact ⟨k+1,subset_closure (s := possible S) ⟨k,hk,lt_add_one _⟩⟩

theorem Reversible.limit (h : Reversible S U) (hu : Continuous U)
    (hn : ∀ x y k, k ∈ S x y → 0 ≤ k) : Reversible (Passage.limit S) U := by
  constructor
  · intro x y
    have hs : closure (possible S) ⊆ {p : Ticket X | 0 ≤ p.2.2} := by
      apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
      rintro ⟨x,y,r⟩ ⟨k,hk,h⟩
      exact (hn _ _ _ hk).trans h.le
    exact ⟨0,fun r hr => @hs (x,y,r) hr⟩
  · let f := fun p : Ticket X => (p.2.1,p.1,p.2.2 + U p.1 - U p.2.1)
    have ht : MapsTo f (possible S) (possible S) := by
      rintro ⟨x,y,r⟩ ⟨k,hk,hr⟩
      refine ⟨_,h.turn hk,?_⟩
      change k + U x - U y < r + U x - U y
      change k < r at hr
      linarith
    intro x y k hk
    have hh := ht.closure (by unfold f; fun_prop)
    exact @hh (x,y,k) hk

/-- Equality of observable closed budget supports implies equality of
energy differences on every actual reference edge. -/
theorem learn (hs : Reversible S U) (ht : Reversible T V)
    (hu : Continuous U) (hv : Continuous V)
    (ns : ∀ x y k, k ∈ S x y → 0 ≤ k) (nt : ∀ x y k, k ∈ T x y → 0 ≤ k)
    (h : closure (possible S) = closure (possible T)) (e : Edge S x y) :
    U y - V y = U x - V x := by
  have he : limit S = limit T := by unfold limit; rw [h]
  have hh := ht.limit hv nt
  rw [← he] at hh
  exact ((hs.limit hu ns).gauge.mp hh) x y e.limit


assert_kernel_only Edge.limit
assert_kernel_only Reversible.limit
assert_kernel_only learn

end TetraStereo.Engine.RingSaddle.Passage
end
