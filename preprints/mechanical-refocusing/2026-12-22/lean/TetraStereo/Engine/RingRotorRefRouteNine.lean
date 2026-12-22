import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteSupport

/-!
# Ninth order data at one lag identify the first two moments
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n j : ℕ}
    {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

variable {Q R : X × X → X}

/-- At order nine use pure positions. At order seven retain one arbitrary slot.
A second slot through order five suffices unless the linear impulse vanishes,
in which case one slot alone is enough. -/
def Nine (Q R : X × X → X) : Prop :=
  AtRest 9 Q R ∧ Strip 6 Q R ∧ ((∀ v, fderiv ℝ Q (0,0) (0,v) = 0) ∨ Two 3 Q R)

omit [FiniteDimensional ℝ X] in
theorem Nine.four (a : Nine Q R) : One 4 Q R :=
  ⟨fun i hi => a.1 i (by omega),a.2.1.lower (by decide)⟩

theorem support_delta (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hj : j < 2)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (data : Nine (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|)) (x : X) :
    fderiv ℝ (posMap (splitField I e H hh).complete |h|) (0,0)
      (0,delta I e H K f P (j+1) 0 x) = 0 := by
  rcases data.2.2 with all|two
  · exact all _
  have a := splitField I e H hh
  have b := splitField K f P hp
  have af := mixed_analytic (Finset.univ.sigma I) (fun i => e i.1 i.2) H
  have ag := mixed_analytic (Finset.univ.sigma K) (fun i => f i.1 i.2) P
  have g := mixed_cubic (Finset.univ.sigma K) (fun i => f i.1 i.2) P
  refine support (m := 2*j+1) (hg := b.complete) af ag a.work b.work g.still
    ⟨two.1.lower (by omega),fun k hk => two.2 k (by omega)⟩ (delta_smooth I e H K f P _) ?_ ?_ x
  · rw [show 2*j+1+1+1 = 2*(j+1)+1 by omega]
    exact Modal.remainder he hf cn j lo
  simp [delta_read he hf]

theorem nine_moments [Nontrivial Y] (p : PairTests J) (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
    (data : Nine (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|)) :
    ∀ j < 2, ∀ i, mom I e i j = mom K f i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have lo := fun k hk => ih k hk (by omega)
    have eq := delta_zero he hf hh hp cn hn hj lo (fun k hk => data.1 k (by omega))
      (data.2.1.lower (by omega)) (support_delta he hf hh hp cn hj lo data)
    refine lower_mom (W := ⊥) (H := H) (P := P) p he hf ?_ j (fun x => ?_)
    · intro x hx
      change x = 0 at hx
      simp [hx]
    exact eq x

assert_kernel_only Nine
assert_kernel_only Nine.four
assert_kernel_only support_delta
assert_kernel_only nine_moments

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
