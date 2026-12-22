import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportEliminate

/-!
# A single velocity input at arbitrary spectra for at most two nodes per profile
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

/-- Through degree 2n+5 in position, with one velocity input only through
total degree 2n+3. -/
def Single (n : ℕ) (Q R : X × X → X) : Prop :=
  AtRest (2*n+5) Q R ∧ Strip (2*n+2) Q R

omit [FiniteDimensional ℝ X] in
theorem Single.four (a : Single n Q R) (hn : 1 ≤ n) : One 4 Q R :=
  ⟨fun i hi => a.1 i (by omega),a.2.lower (by omega)⟩

theorem single_moments [Nontrivial Y] (p : PairTests J) (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0) (ht : n ≤ 2)
    (data : Single n (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|)) :
    ∀ j < n, ∀ i, mom I e i j = mom K f i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have lo := fun k hk => ih k hk (by omega)
    have eq := vanish he hf hh hp cn hn lo (fun k hk => data.1 k (by omega))
      (data.2.lower (by omega)) (by omega)
    refine lower_mom (W := ⊥) (H := H) (P := P) p he hf ?_ j (fun x => ?_)
    · intro x hx
      change x = 0 at hx
      simp [hx]
    exact eq x

theorem certify_single [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hn : h ≠ 0) (hn' : 1 ≤ n) (ht : n ≤ 2) (cap : ∀ i, (I i ∪ K i).card ≤ n)
    (hj : Single n (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (base : ∀ t ∈ L, fderiv ℝ (posMap (splitField I e H hh).complete |t|) (0,0) =
      fderiv ℝ (posMap (splitField K f P hp).complete |t|) (0,0)) :
    observation (field I e H) L = observation (field K f P) L ∧ Same I e K f := by
  obtain ⟨R,hr,cn,eq⟩ := one_calibration hf hh hp hn (hj.four hn')
  have hj' := hj
  rw [eq |h| (hj.four hn').2.base] at hj'
  have hs := same_two cap (single_moments p he hf hh hr cn hn ht hj')
  exact ⟨position_observation (splitField I e H hh).complete (splitField K f P hp).complete
    (splitField I e H hh).regular (splitField K f P hp).regular
    (fun t ht => extrapolate he hf hh hp hn (hj.four hn') hs _ (base t ht)),hs⟩

/-- A single velocity input suffices for one or two nodes per profile,
including partially refocused spectra. -/
theorem single_iff [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (hn' : 1 ≤ n) (ht : n ≤ 2) (cap : ∀ i, (I i ∪ K i).card ≤ n) :
    observation (field I e H) L = observation (field K f P) L ↔
      Single n (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|) ∧
      ∀ t ∈ L, fderiv ℝ (posMap (splitField I e H hh).complete |t|) (0,0) =
      fderiv ℝ (posMap (splitField K f P hp).complete |t|) (0,0) := by
  refine ⟨fun ho => ?_,fun d => (certify_single p he hf hh hp hn hn' ht cap d.1 d.2).1⟩
  have e := (data_iff p he hf hh hp hl hn hn' cap).mp ho
  exact ⟨⟨e.1.1,e.1.2.1⟩,e.2⟩

assert_kernel_only Single
assert_kernel_only Single.four
assert_kernel_only single_moments
assert_kernel_only certify_single
assert_kernel_only single_iff

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
