import TetraStereo.Gaussian.ScalarNegativeEnvelope
import TetraStereo.Gaussian.ScalarRealLaw
import TetraStereo.Gaussian.ScalarRealMaximum

/-!
# Graviterra — the distribution of row degrees

Any width has the same optimal revenue per output and an optimizer
exists. The resulting row curve is the transform of a unique finite
measure with mass at most one. Its vanishing is equivalent to avoidance,
exactly as for the column law.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain Grid MeasureTheory RealDegree
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  {t : ℝ}

local notation "B" => universal_perfect S
local notation "C" => universal_reverse S

include hd cl l hx keep

theorem row_optimum (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) (J : Type) [Fintype J] :
    IsGreatest {v : ℝ | ∃ A : Set (Index (n+1) J → Space S), D.has A ∧ revenue X t A = v}
      (Fintype.card J * rowCurve D X ((n:ℝ)+1+t)) := by
  obtain ⟨Y,hy,h⟩ := adjoint B hx
  have he : InAmbient (ambient S) (opposite hd B C l) := inside hd B C l
  have ce : ScalarGenerated.Closed (ambient S) (opposite hd B C l) := closed hd B C l cl
  have ky : Preserves (opposite hd B C l) Y := preserve he B C (backward hd B C l) h keep
  rw [row_eq_opposite hd cl l hx keep B C hy h]
  obtain ⟨⟨P,hp,e⟩,upper⟩ := History.optimal_width he ce (linear hd B C l) hy ky ht n J
  constructor
  · obtain ⟨A,ha,rfl⟩ := witness hp
    exact ⟨A,ha,(identity B h hx hy (hd ha) t).symm.trans e⟩
  rintro _ ⟨A,ha,rfl⟩
  exact upper ⟨_,forward hd B C l ha,identity B h hx hy (hd ha) t⟩

theorem profile : Profile (rowCurve D X) := by
  obtain ⟨Y,hy,h⟩ := adjoint B hx
  rw [row_eq_opposite hd cl l hx keep B C hy h]
  have he : InAmbient (ambient S) (opposite hd B C l) := inside hd B C l
  exact History.profile he (closed hd B C l cl)
    (preserve he B C (backward hd B C l) h keep)

theorem unique_law : ∃! μ : Measure ℝ, Represents μ (rowCurve D X) :=
  (profile hd cl l hx keep).representation

def law (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
    (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X) :
    Measure ℝ := (profile hd cl l hx keep).cdf.measure

theorem real_law : Represents (law hd cl l hx keep) (rowCurve D X) :=
  (profile hd cl l hx keep).represents

theorem avoids_iff : Avoids D X ↔ law hd cl l hx keep = 0 := by
  obtain ⟨Y,hy,h⟩ := adjoint B hx
  have he : InAmbient (ambient S) (opposite hd B C l) := inside hd B C l
  have ce : ScalarGenerated.Closed (ambient S) (opposite hd B C l) := closed hd B C l cl
  have ly := linear hd B C l
  have ky : Preserves (opposite hd B C l) Y := preserve he B C (backward hd B C l) h keep
  have e : law hd cl l hx keep = History.law _ _ he ce ky := by
    have a := real_law hd cl l hx keep
    rw [row_eq_opposite hd cl l hx keep B C hy h] at a
    exact a.unique (History.real_law he ce ky)
  rw [e,← History.avoids_iff he ce ly hy ky]
  constructor
  · exact fun a => (admissible hd cl he ce ly ⟨hx,keep,a⟩ hy B C (backward hd B C l) h).avoids
  exact fun a => (admissible he ce hd cl l ⟨hy,ky,a⟩ hx C B (forward hd B C l)
    (fun _ _ => (h _ _).symm)).avoids

#print axioms row_optimum
#print axioms profile
#print axioms unique_law
#print axioms real_law
#print axioms avoids_iff

end Graviterra.ScalarIteration.Negative
end
