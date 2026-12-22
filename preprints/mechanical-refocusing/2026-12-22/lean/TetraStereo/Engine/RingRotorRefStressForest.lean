import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStressPropagation

/-! # Propagation from one active edge on a bipartite spring graph -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Filter Set Refocus
open scoped Topology InnerProductSpace

variable {X Y ι V Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
  {W : Submodule ℝ X} {g f : ι → Y → Y} {x : X}


namespace Bipartite
variable (G : Bipartite V J) (p : ι → Stretch) {t : ℝ} {T M : Set ℝ} {Z : X → ℝ}

def untouched (i : ι) := ∀ a, 0 < (p a).rest → G.L i ≠ G.L a ∧ G.R i ≠ G.R a

/-- Every remaining edge has a cut separating its ends and no other
remaining pair. This is the bridge characterization of a forest. -/
def Forest := ∀ i, G.untouched p i → ∃ S : Finset V, (∑ v ∈ S, G.s v i) ≠ 0 ∧
    ∀ j, G.untouched p j → j ≠ i → (∑ v ∈ S, G.s v j) = 0

variable (ha : ∃ a, 0 < (p a).rest)
include ha

include G in
theorem no_edge (ht : t ∈ T) (hn : t ≠ 0) (i : ι) (z : Y)
    (h : (J i).adjoint z ∈ quiet (Stretch.stiffness J p) (Stretch.test J p) T) : z = 0 := by
  obtain ⟨q,hq⟩ := (G.stars p ht hn ha).seen i
  have e := (G.rows p ht hn).kill q _ h
  rw [(G.rows p ht hn).edge] at e
  exact (smul_eq_zero.mp e).resolve_left hq

theorem free (ht : t ∈ T) (hn : t ≠ 0) (hf : G.Forest p) :
    G.toIncidence.Free (G.rows p ht hn) :=
  (G.stars p ht hn ha).forest hf

theorem global_laws (ht : t ∈ closure T) (hn : t ≠ 0)
    (hv : Work (assembled J g) Z)
    (he : observation (Stretch.force J p) T = observation (assembled J g) M)
    (hf : G.Forest p) (i : ι) (z : Y) :
    (p i).pull z - g i z = (p i).pull 0 - g i 0 :=
  G.toIncidence.centered (Stretch.split J p) hv _ (G.free p ha ht hn hf) he i z

theorem one_side (ht : t ∈ closure T) (hn : t ≠ 0)
    (hv : Work (assembled J g) Z)
    (he : observation (Stretch.force J p) T = observation (assembled J g) M)
    (hs : (∀ i j, G.untouched p i → G.untouched p j → G.L i = G.L j) ∨
      (∀ i j, G.untouched p i → G.untouched p j → G.R i = G.R j)) (i : ι) (z : Y) :
    (p i).pull z - g i z = (p i).pull 0 - g i 0 :=
  G.toIncidence.centered (Stretch.split J p) hv _ ((G.stars p ht hn ha).one_side hs) he i z

theorem patch_laws [Fintype V] (ht : t ∈ closure T) (hn : 0 < t)
    (hv : Work (assembled J g) Z) (hf : G.Forest p) {D : Set X} {y : X} {B : ℝ}
    (hx : D ∈ 𝓝 x) (hy : D ∈ 𝓝 ((Stretch.split J p).complete.atTime t (x,y)).1)
    (hp : kinetic y < B) (hq : kinetic ((Stretch.split J p).complete.atTime t (x,y)).2 < B)
    (he : LocalView (Stretch.force J p) (assembled J g) T M D B) :
    ∀ᶠ z in 𝓝 (0:Y), ∀ i, Incidence.inc J (fun j => (p j).pull) g x i z = 0 :=
  G.toIncidence.patch (Stretch.split J p) hv (Stretch.smooth _ _) ht hn _
    (G.free p ha (mem_singleton t) hn.ne' hf) hx hy hp hq he

assert_kernel_only no_edge
assert_kernel_only global_laws
assert_kernel_only one_side
assert_kernel_only patch_laws
end Bipartite
end TetraStereo.Engine.RingSaddle.Passage
end
