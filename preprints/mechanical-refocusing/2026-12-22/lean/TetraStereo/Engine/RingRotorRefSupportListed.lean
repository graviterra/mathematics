import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportParity

/-!
# Explicit parity-reduced derivatives at one selected lag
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
    {Q R : X × X → X}

/-- At n = 2 the two groups have indices 1,3,5,7,9 and 0,2,4,6.
The final argument in the second group is purely vertical. -/
def Listed (n : ℕ) (Q R : X × X → X) : Prop :=
  (∀ i ≤ 2*n+5, Odd i → ∀ v : Fin i → X,
    iteratedFDeriv ℝ i Q 0 (fun j => (v j,0)) =
    iteratedFDeriv ℝ i R 0 (fun j => (v j,0))) ∧
  (∀ i ≤ 2*n+2, Even i → ∀ (v : Fin i → X) (p : X),
    iteratedFDeriv ℝ (i+1) Q 0 (Fin.snoc (α := fun _ => X × X) (fun j => (v j,0)) (0,p)) =
    iteratedFDeriv ℝ (i+1) R 0 (Fin.snoc (α := fun _ => X × X) (fun j => (v j,0)) (0,p)))

omit [FiniteDimensional ℝ X] in
theorem listed_iff (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R)
    (nq : ∀ x, Q (-x) = -Q x) (nr : ∀ x, R (-x) = -R x) :
    Single n Q R ↔ Listed n Q R := by
  constructor
  · intro e
    constructor
    · intro i hi _ v
      rw [← pure_eq hq,← pure_eq hr,e.1 i hi]
    intro i hi _ v p
    rw [← mixed_eq hq,← mixed_eq hr,e.2 i hi]
  intro e
  have hp : AtRest (2*n+5) Q R := by
    intro i hi
    ext v
    rw [pure_eq hq,pure_eq hr]
    rcases Nat.even_or_odd i with ev|od
    · rw [zero_even hq nq ev,zero_even hr nr ev]
    exact e.1 i hi od v
  refine ⟨hp,?_⟩
  intro i hi
  ext v : 1
  apply ContinuousLinearMap.ext
  intro z
  rcases Nat.even_or_odd i with ev|od
  · rw [show z = (z.1,(0:X)) + (0,z.2) by simp,map_add,map_add,
      first_eq hq,first_eq hr,hp (i+1) (by omega),mixed_eq hq,mixed_eq hr,e.2 i hi ev]
  have k : Even (i+1) := by obtain ⟨a,eq⟩ := od; exact ⟨a+1,by omega⟩
  rw [mixed_eq hq,mixed_eq hr,zero_even hq nq k,zero_even hr nr k]

theorem sensor_iff (I K : ι → Finset ℝ) (e f : ι → ℝ → Bond X Y)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric) (t : ℝ) :
    Single n (posMap (splitField I e H hh).complete t) (posMap (splitField K f P hp).complete t) ↔
    Listed n (posMap (splitField I e H hh).complete t) (posMap (splitField K f P hp).complete t) := by
  have a := splitField I e H hh
  have b := splitField K f P hp
  have af := mixed_analytic (Finset.univ.sigma I) (fun i => e i.1 i.2) H
  have ag := mixed_analytic (Finset.univ.sigma K) (fun i => f i.1 i.2) P
  refine listed_iff (posMap_analytic a.complete af t).contDiff
    (posMap_analytic b.complete ag t).contDiff ?_ ?_
  · exact fun x => congrArg Prod.fst (a.complete.atTime_odd a.regular
      (mixed_odd (Finset.univ.sigma I) (fun i => e i.1 i.2) H) t x)
  exact fun x => congrArg Prod.fst (b.complete.atTime_odd b.regular
    (mixed_odd (Finset.univ.sigma K) (fun i => f i.1 i.2) P) t x)

theorem selected_iff [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (hn' : 1 ≤ n) (ht : n ≤ 2) (cap : ∀ i, (I i ∪ K i).card ≤ n) :
    observation (field I e H) L = observation (field K f P) L ↔
      Listed n (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|) ∧
      ∀ t ∈ L, fderiv ℝ (posMap (splitField I e H hh).complete |t|) (0,0) =
      fderiv ℝ (posMap (splitField K f P hp).complete |t|) (0,0) := by
  rw [single_iff p he hf hh hp hl hn hn' ht cap,sensor_iff I K e f hh hp]

assert_kernel_only Listed
assert_kernel_only listed_iff
assert_kernel_only sensor_iff
assert_kernel_only selected_iff

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
