import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassNewton

/-!
# Identification after forgetting velocities, durations and probabilities
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


/-- Record only which open sets of endpoints and strict energy budgets
are possible. Durations and directions of velocities are discarded. -/
def observation (F : X → X) (L : Set ℝ) :=
  closure (possible (travel F L))

theorem force_of_gradient (hf : Work F U) (hg : Work G V) (x : X)
    (he : fderiv ℝ (U - V) x = 0) : F x = G x := by
  have h := ((hf x).sub (hg x)).fderiv.symm.trans he
  have hd : innerSL ℝ (-F x) = innerSL ℝ (-G x) := sub_eq_zero.mp h
  exact neg_injective (ext_inner_right ℝ fun u => DFunLike.congr_fun hd u)

theorem recover (hf : Work F U) (hg : Work G V)
    (hc : Covers S L) (hl : Rich L)
    (he : ∀ x y, Edge S x y → U y - V y = U x - V x) :
    F = G ∧ ∀ x y, U y - U x = V y - V x := by
  have hd : Differentiable ℝ (U - V) := hf.diff.sub hg.diff
  exact ⟨funext fun x => force_of_gradient hf hg x (hc.gradient hl hd he x),
    fun x y => by
      have hh : U y - V y = U x - V x := hc.unique hl hd he x y
      linarith only [hh]⟩

/-- Even an unknown, different competing schedule is harmless.
Only the reference system needs to be complete and to have a rich
set of sampled durations. No dependence on initial data is assumed. -/
theorem identify (hf : Work F U) (hg : Work G V) (hc : Complete F)
    (hl : Rich L) (he : observation F L = observation G M) :
    F = G ∧ ∀ x y, U y - U x = V y - V x :=
  recover hf hg (hc.covers L) hl fun _ _ =>
    learn (hf.reverse L) (hg.reverse M) hf.diff.continuous hg.diff.continuous
      travel_nonneg travel_nonneg he

theorem identify_iff (hf : Work F U) (hg : Work G V) (hc : Complete F)
    (hl : Rich L) : observation F L = observation G L ↔ F = G :=
  ⟨fun he => (identify hf hg hc hl he).1, fun h => h ▸ rfl⟩

/-- Universal identifying schedules on Euclidean Newton systems.
For the necessity direction it will suffice to use a single coordinate. -/
def Identifies (L : Set ℝ) : Prop :=
  ∀ {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {f g : Y → Y} {u v : Y → ℝ}, Work f u → Work g v → Complete f →
    observation f L = observation g L → f = g

theorem Rich.identifies (hl : Rich L) : Identifies L :=
  fun hf hg hc he => (identify hf hg hc hl he).1


assert_kernel_only force_of_gradient
assert_kernel_only recover
assert_kernel_only identify
assert_kernel_only identify_iff
assert_kernel_only Rich.identifies

end TetraStereo.Engine.RingSaddle.Passage
end
