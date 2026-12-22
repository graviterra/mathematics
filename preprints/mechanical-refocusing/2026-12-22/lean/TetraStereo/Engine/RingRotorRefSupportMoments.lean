import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportDark

/-!
# The two input argument for arbitrary profile orders
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n j : ℕ}
    {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

variable {Q R : X × X → X}

/-- Target force degree 2n+1. Pure positions are compared through four
extra degrees. One arbitrary slot uses two extra degrees. A second
slot through degree 2n+1 is needed only for a nonzero impulse. -/
def Data (n : ℕ) (Q R : X × X → X) : Prop :=
  AtRest (2*n+5) Q R ∧ Strip (2*n+2) Q R ∧
    ((∀ v, fderiv ℝ Q (0,0) (0,v) = 0) ∨ Two (2*n-1) Q R)

omit [FiniteDimensional ℝ X] in
theorem Data.four (a : Data n Q R) (hn : 1 ≤ n) : One 4 Q R :=
  ⟨fun i hi => a.1 i (by omega),a.2.1.lower (by omega)⟩

theorem image_support (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hj : j < n)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (data : Data n (posMap (splitField I e H hh).complete |h|)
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

theorem moments_of_data [Nontrivial Y] (p : PairTests J) (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
    (data : Data n (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|)) :
    ∀ j < n, ∀ i, mom I e i j = mom K f i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have lo := fun k hk => ih k hk (by omega)
    have eq := zero_discrepancy he hf hh hp cn hn lo (fun k hk => data.1 k (by omega))
      (data.2.1.lower (by omega)) (image_support he hf hh hp cn hj lo data)
    refine lower_mom (W := ⊥) (H := H) (P := P) p he hf ?_ j (fun x => ?_)
    · intro x hx
      change x = 0 at hx
      simp [hx]
    exact eq x

assert_kernel_only Data
assert_kernel_only Data.four
assert_kernel_only image_support
assert_kernel_only moments_of_data

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
