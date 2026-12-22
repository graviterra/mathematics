import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPairGraph
import TetraStereo.Engine.RingRotorRefNetworkJet

/-!
# Unknown active graph from pooled reports or a common local germ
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


variable {j : ℝ} [Nontrivial Y]

/-- No knowledge of the shared harmonic background or of the two
schedules is needed. Their respective nonzero lags may differ. -/
theorem PairTests.survey (p : PairTests J)
    (he : ∀ i, (e i).J = J i) (hf : ∀ i, (f' i).J = J i)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (ht : h ∈ closure L) (hn : h ≠ 0) (hj : j ∈ closure M) (hm : j ≠ 0)
    (ho : observation (mixed I e H) L = observation (mixed I' f' P) M) :
    SameActive I I' e f' :=
  (p.recovers (H := H) (P := P) he hf).mp
    (residual_global (mixed_split I e H hh) (mixed_split I' f' P hp) ht hn hj hm ho)

theorem PairTests.germ (p : PairTests J)
    (he : ∀ i, (e i).J = J i) (hf : ∀ i, (f' i).J = J i)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hs : mixed I e H x = 0) (hs' : mixed I' f' P x = 0)
    (ht : h ∈ closure L) (hn : 0 < h) (hj : j ∈ closure M) (hm : 0 < j)
    (ho : SameGerm (mixed I e H) (mixed I' f' P) L M x) :
    SameActive I I' e f' :=
  (p.recovers (H := H) (P := P) he hf).mp
    (residual_germ (mixed_split I e H hh) (mixed_split I' f' P hp)
      (mixed_analytic I e H) (mixed_analytic I' f' P) hs hs' ht hn hj hm ho)

omit [Nontrivial Y] in
theorem zero_mixed : mixed I e H 0 = 0 := by
  simp [mixed,Finset.sum_apply,Bond.force]

assert_kernel_only PairTests.survey
assert_kernel_only PairTests.germ
assert_kernel_only zero_mixed

end TetraStereo.Engine.RingSaddle.Passage
end
