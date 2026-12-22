import TetraStereo.Gaussian.ProbabilityMaskKernel

/-!
# Graviterra — the exact convex combination of all projected observations

An experiment may use any finite number of equations, arbitrary auxiliary
variables and any output coordinates. The same proportions apply throughout.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter ScalarTable ScalarTerms ScalarChain ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {a b : ℝ} {A B : Region}
  {X Y Z : AddMonoid.End (Space (gaussian I u hu))}
  {J K L : Type} [Fintype J] [Fintype K] [Fintype L] {P : Set (J → Space (gaussian I u hu))}
  (i o : K → J) (k : L → J)
  (d : Partition A B a b) (x : uniform X) (y : uniform Y) (z : uniform Z)
  (hx : (ambient (gaussian I u hu)).alg.has (ScalarTerms.graph X))
  (hy : (ambient (gaussian I u hu)).alg.has (ScalarTerms.graph Y))
  (hz : (ambient (gaussian I u hu)).alg.has (ScalarTerms.graph Z))
local notation "S" => gaussian I u hu
local notation "M" => mix A B X Y Z
local notation "π₀" => proj I u hu

include d x y z hx hy hz

theorem kernel (hp : (ambient S).alg.has P) (s : stable I u hu P) :
    rank (part (residual i o M) P) =
      a * rank (part (residual i o X) P) + b * rank (part (residual i o Y) P) +
        (1-a-b) * rank (part (residual i o Z) P) := by
  have g (C : Region) : ∀ v ∈ part (residual i o M) P, π₀ C ∘ v ∈ part (residual i o M) P :=
    send i o (T := π₀ C) (s _) (diagonal x y z A B C).eq
  have h := part_has (graph_residual i o (evaluation A B hx hy hz)) hp
  rw [split h g d.dis,
    replace i o s (restrict_left d.dis X Y Z) (diagonal x y z A B A) x,
    replace i o s (restrict_middle d.dis X Y Z) (diagonal x y z A B B) y,
    replace i o s (restrict_right A B X Y Z) (diagonal x y z A B _) z,
    d.first.scales (part_has (graph_residual i o hx) hp) (invariant i o s x),
    d.second.scales (part_has (graph_residual i o hy) hp) (invariant i o s y),
    remaining (part_has (graph_residual i o hz) hp) (invariant i o s z) d]

theorem scores (hp : (ambient S).alg.has P) (s : stable I u hu P) :
    score (ranked S) P i o k M =
      a * score (ranked S) P i o k X + b * score (ranked S) P i o k Y +
        (1-a-b) * score (ranked S) P i o k Z := by
  have g : stable I u hu (part (ScalarTable.select k) P) := by
    intro f v hv
    refine ⟨s f v hv.1,funext fun j => ?_⟩
    have e : v (k j) = 0 := congrFun hv.2 j
    change MatrixSlots.operation I u hu f (v (k j)) = 0
    rw [e,AddMonoidHom.map_zero]
  have h := kernel i o d x y z hx hy hz hp s
  have b' := kernel i o d x y z hx hy hz (part_has (select_has _ k) hp) g
  rw [ScalarIteration.projected i o k hp (evaluation A B hx hy hz),
    ScalarIteration.projected i o k hp hx,ScalarIteration.projected i o k hp hy,
    ScalarIteration.projected i o k hp hz,b'] at h
  linarith only [h]

#print axioms kernel
#print axioms scores

end Graviterra.ProbabilityMask
end
