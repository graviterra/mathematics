import TetraStereo.Gaussian.ProbabilityWeights
import TetraStereo.Gaussian.ProbabilityWeightsCore

/-!
# Graviterra — the weight equations force an arithmetic graph

This conclusion does not assume the diagram is selected or linear.
Every diagram contains the full two-variable set. Its one-call
unprojected scores detect the arithmetic graph.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear ScalarTable ScalarTerms
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} {a b c d : ℝ}
  {D : Old (Space (gaussian I u hu))} {X Y : AddMonoid.End (Space (gaussian I u hu))}

local notation "S" => gaussian I u hu
local notation "W" => Space S
local notation "𝟙" => AddMonoidHom.id W
local notation "𝟚" => Gaussian.Cycle.twice W
local notation "U₀" => shear I u hu

theorem Weighted.graph (x : Weighted D a b X) :
    (ambient S).alg.has (ScalarTerms.graph X) := by
  have one : rank (ScalarTerms.graph 𝟙) = 1 :=
    graph_rank (ranks S) (Y := 𝟙) (ambient S).alg.diag
  have two : rank (ScalarTerms.graph 𝟚) = 1 :=
    graph_rank (ranks S) (Y := 𝟚)
      ((ambient S).alg.pull (fun t : Option Bool => t.elim true (fun _ => false)) (ranks S).add)
  have third : rank (ScalarTerms.graph (U₀)) = 1 :=
    graph_rank (ranks S) (Y := U₀) (has_graph S (stageShear I u hu))
  apply score_names
  rw [x D.full (fun _ : Unit => false) (fun _ => true) id,
    score_graph,score_graph,score_graph,one,two,third]
  ring

theorem Weighted.agrees (x : Weighted D a b X) (y : Weighted D a b Y) :
    Agrees (ranked S) D X Y := by
  intro J K L _ _ _ P hp i o k
  exact (x hp i o k).trans (y hp i o k).symm

theorem Weighted.kernels (x : Weighted D a b X)
    {J K : Type} [Fintype J] [Fintype K] {P : Set (J → W)} (hp : D.has P) (i o : K → J) :
    rank (part (residual i o X) P) =
      a * rank (part (residual i o 𝟙) P) +
      b * rank (part (residual i o 𝟚) P) +
      (1-a-b) * rank (part (residual i o U₀) P) := by
  simpa only [score_identity] using x hp i o id

#print axioms Weighted.graph
#print axioms Weighted.agrees
#print axioms Weighted.kernels

end Graviterra.ProbabilityMask
