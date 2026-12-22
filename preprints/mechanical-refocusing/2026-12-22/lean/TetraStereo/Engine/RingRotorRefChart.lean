import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRank

/-!
# Building a local chart one two-leg trip at a time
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


/-- A family of n-step routes with a specified terminal derivative. -/
def Charts (R : X → X → Prop) (x : X) (n : ℕ) (A : X →L[ℝ] X) :=
  ∃ f : X → X, f 0 = x ∧ HasStrictFDerivAt f A 0 ∧ ∀ᶠ y in 𝓝 (0:X), Route R x n (f y)

omit [FiniteDimensional ℝ X] in
theorem Charts.stay (R : X → X → Prop) (x : X) : Charts R x 0 0 :=
  ⟨fun _ => x,rfl,hasStrictFDerivAt_const _ _,Eventually.of_forall fun _ => Route.stay⟩

theorem Charts.covers (c : Charts R x n A) (hA : A.range = ⊤) :
    ∀ᶠ y in 𝓝 x, Route R x n y := by
  obtain ⟨f,hi,df,hf⟩ := c
  have ht := df.map_nhds_eq_of_surj hA
  rw [hi] at ht
  rw [← ht]
  exact hf

/-- Launch from the old destination and reverse at arrival. The unperturbed
return cancels the outgoing leg. A perturbation of the reverse velocity
adds the chosen rank-one derivative without losing the old ones. -/
theorem Charts.via {hc : Complete F} (c : Charts R x n A) (hd : ContDiff ℝ 1 F)
    (p v : X) (l : X →L[ℝ] ℝ) (ho : ∀ᶠ z in 𝓝 (rev (hc.atTime h (x,p))),
      R z.1 (hc.atTime h z).1) :
    Charts R x (n+1) (A + l.smulRight (verticalBlock hc h (rev (hc.atTime h (x,p))) v)) := by
  obtain ⟨f,hi,df,hf⟩ := c
  let P := hc.atTime h
  let Z := fun y => (f y,p)
  let J := (ContinuousLinearMap.fst ℝ X X).prod (-(ContinuousLinearMap.snd ℝ X X))
  let Y := fun y => rev (P (Z y))
  let W := fun y => Y y + ((0:X),l y • v)
  have ds (z : X × X) := (Census.linearization hc hd z).2 h
  have dz := df.prodMk (hasStrictFDerivAt_const p (0:X))
  have dy := (J.hasStrictFDerivAt (x := P (Z 0))).comp (0:X) ((ds (Z 0)).comp (0:X) dz)
  have dw := dy.add ((hasStrictFDerivAt_const (𝕜 := ℝ) (0:X) (0:X)).prodMk
    ((l.hasStrictFDerivAt (x := 0)).smul_const v))
  have hw : W 0 = rev (P (x,p)) := by simp [W,Y,Z,hi]
  have ry (y) : (P (Y y)).1 = f y := congrArg Prod.fst (Census.reversible hc hd h (Z y))
  refine ⟨fun y => (P (W y)).1,?_,?_,?_⟩
  · change (P (W 0)).1 = x
    rw [hw]
    have k := congrArg Prod.fst (Census.reversible hc hd h (x,p))
    exact k
  · convert ((ds (W 0)).comp (0:X) dw).fst using 1
    apply ContinuousLinearMap.ext
    intro t
    change A t + l t • _ =
      (Census.jacobian hc (W 0) h
        (rev (Census.jacobian hc (Z 0) h (A t,0)) + (0,l t • v))).1
    rw [hw,show Z 0 = (x,p) by simp [Z,hi],map_add,Census.reversed_variation hc hd,
      show ((0:X),l t • v) = l t • ((0:X),v) by simp,map_smul]
    rfl
  · have cy : ContinuousAt Y 0 := dy.hasFDerivAt.continuousAt
    have cw : ContinuousAt W 0 := dw.hasFDerivAt.continuousAt
    have ey : Y 0 = rev (hc.atTime h (x,p)) := by simp [Y,Z,hi,P]
    have ew : W 0 = rev (hc.atTime h (x,p)) := hw
    filter_upwards [hf,cy.eventually (ey.symm ▸ ho),cw.eventually (ew.symm ▸ ho)] with y h1 h2 h3
    rw [ry y] at h2
    refine h1.via h2 ?_
    rw [show (Y y).1 = (W y).1 by simp [W]]
    exact h3

assert_kernel_only Charts.stay
assert_kernel_only Charts.covers
assert_kernel_only Charts.via

end TetraStereo.Engine.RingSaddle.Passage
end
