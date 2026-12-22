import TetraStereo.Gaussian.ProbabilityMaskScores
import TetraStereo.Gaussian.ScalarMixInvertible
import TetraStereo.Gaussian.ScalarRealIdentification

/-!
# Graviterra — arbitrary real mixtures with two named operators

The old operators commute with every prefix selector because the
selectors preserve their graphs. The third operator need only commute
with those selectors and avoid all old quotient predictions.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter ScalarTable ScalarTerms ScalarChain ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {a b : ℝ} {A B : Region}
  {X Y U : AddMonoid.End (Space (gaussian I u hu))}
  {D : Old (Space (gaussian I u hu))}
local notation "S" => gaussian I u hu
local notation "op" => MatrixSlots.operation I u hu

theorem visible (keep : ∀ f, Preserves D (op f)) (hx : D.has (ScalarTerms.graph X)) :
    uniform X := by
  intro f
  apply AddMonoidHom.ext
  intro v
  exact keep f hx (ScalarLift.pair v (X v)) rfl

theorem realizes (hd : InAmbient (ambient S) D) (keep : ∀ f, Preserves D (op f))
    (hx : D.has (ScalarTerms.graph X)) (hy : D.has (ScalarTerms.graph Y))
    (kx : Preserves D X) (ky : Preserves D Y) (apart : ∀ v, X v = Y v → v = 0)
    (hu' : Admissible D U) (z : uniform U) (d : Partition A B a b) :
    Mixture D X Y U (mix A B X Y U) a b :=
  ⟨hx,hy,apart,kx,ky,hu',evaluation _ _ (hd hx) (hd hy) hu'.graph,d.a_pos,d.b_pos,d.rest,
    fun hp => kernel prev next d (visible keep hx) (visible keep hy) z
      (hd hx) (hd hy) hu'.graph (hd hp) (fun f => keep f hp)⟩

local notation "𝟙" => AddMonoidHom.id (Space S)
local notation "𝟚" => Gaussian.Cycle.twice (Space S)

def action (A B : Region) (U : AddMonoid.End (Space S)) := mix A B 𝟙 𝟚 U

theorem double_bijective {V : Type} [AddCommGroup V] [Module ℚ V] :
    Bijective (Gaussian.Cycle.twice V) :=
  Gaussian.Cycle.scale_projection (AddMonoidHom.id V) (fun _ => rfl)

theorem double_stable (hd : InAmbient (ambient S) D) : Preserves D 𝟚 := by
  intro J _ P hp v hv
  have a := hd hp
  have h := (ambient S).diff a hv ((ambient S).diff a ((ambient S).zero a) hv)
  rw [zero_sub,sub_neg_eq_add] at h
  exact h

theorem separated {V : Type} [AddCommGroup V] (x : V)
    (e : AddMonoidHom.id V x = Gaussian.Cycle.twice V x) : x = 0 := by
  have h : x+0 = x+x := (add_zero _).trans e
  exact (add_left_cancel h).symm

theorem preserving (hd : InAmbient (ambient S) D) (keep : ∀ f, Preserves D (op f))
    (gen : Admissible D U) (A B : Region) : Preserves D (action A B U) :=
  keeps (X := 𝟙) (Y := 𝟚) (Z := U) A B hd keep (fun _ _ h => h) (double_stable hd) gen.keep

theorem observations (hd : InAmbient (ambient S) D) (keep : ∀ f, Preserves D (op f))
    (q : Mixture D X Y U (mix A B X Y U) a b) (z : uniform U) (d : Partition A B a b)
    {J K L : Type} [Fintype J] [Fintype K] [Fintype L]
    {P : Set (J → Space S)} (p : D.has P) (i o : K → J) (k : L → J) :
    score (ranked S) P i o k (mix A B X Y U) =
      a * score (ranked S) P i o k X + b * score (ranked S) P i o k Y +
        (1-a-b) * score (ranked S) P i o k U :=
  scores i o k d (visible keep q.first) (visible keep q.second)
    z (hd q.first) (hd q.second) q.generic.graph (hd p) (fun f => keep f p)

variable [Module ℚ (Space (gaussian I u hu))]
  (hd : InAmbient (ambient (gaussian I u hu)) D) (l : WithLinear D ℚ)
  (keep : ∀ f, Preserves D (MatrixSlots.operation I u hu f))
  (gen : Admissible D U) (z : uniform U) (d : Partition A B a b)
include hd l keep gen z d

theorem experiment : Mixture D 𝟙 𝟚 U (action A B U) a b :=
  realizes hd keep D.diag (Gaussian.Cycle.twice_old l) (fun _ _ h => h)
    (double_stable hd) separated gen z d

omit hd gen in
theorem invertible (bU : Bijective U) : Bijective (action A B U) :=
  bijective (visible (X := 𝟙) keep D.diag) (visible keep (Gaussian.Cycle.twice_old l))
    z d.dis bijective_id double_bijective bU


#print axioms visible
#print axioms realizes
#print axioms double_bijective
#print axioms double_stable
#print axioms separated
#print axioms experiment
#print axioms invertible
#print axioms preserving
#print axioms observations

end Graviterra.ProbabilityMask
end
