import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPairRecover
import TetraStereo.Engine.RingRotorRefCycle

/-!
# Testing all pairs on an arbitrary labelled simple graph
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

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {P : X →L[ℝ] X}


namespace SitePair
variable {α : Type} [Fintype α] {s t : ι → α} {c : α → ℝ}
abbrev Config (α Y : Type) := PiLp 2 (fun _ : α => Y)


/-- 'c' is reciprocal square root mass at each site. One orientation
per edge is chosen in the universe of possible active pairs. -/
def maps (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (s t : ι → α) (c : α → ℝ) (i : ι) : Config α Y →L[ℝ] Y :=
  c (s i) • PiLp.proj 2 (fun _ : α => Y) (s i) -
    c (t i) • PiLp.proj 2 (fun _ : α => Y) (t i)

def Simple (s t : ι → α) :=
  (∀ i, s i ≠ t i) ∧
    ∀ i j, (s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j) → i = j

theorem tests (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hs : Simple s t) (hc : ∀ u, 0 < c u) :
    PairTests (maps Y s t c) := by
  classical
  intro i z
  let site (u : α) (v : Y) : Config α Y :=
    WithLp.toLp 2 fun r => (c r)⁻¹ • (if r = u then v else 0)
  have ev (u : α) (v : Y) (j : ι) :
      maps Y s t c j (site u v) =
        (if s j = u then v else 0) - (if t j = u then v else 0) := by
    change c (s j) • (site u v) (s j) - c (t j) • (site u v) (t j) = _
    simp only [site,smul_inv_smul₀ (hc _).ne']
  refine ⟨site (s i) z,site (t i) (-z),?_,?_,?_⟩
  · simp [ev,(hs.1 i).symm]
  · simp [ev,hs.1 i]
  · intro j hj
    rw [ev,ev]
    have h := hs.2 j i
    have hn := hs.1 i
    split_ifs <;> first | left; exact sub_self _ | right; exact sub_self _ | exfalso; apply hj; apply h; grind

end SitePair

assert_kernel_only SitePair.tests

end TetraStereo.Engine.RingSaddle.Passage
end
