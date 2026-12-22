import TetraStereo.Gaussian.ScalarNegativeCredit
import TetraStereo.Gaussian.ScalarSignalBound

/-!
# Graviterra — readout bound for loss of score

Under rank duality the negative direction uses the profile of the
adjoint experiment. The coefficient of the charge is still the rank
of the original input image. A self-dual diagram with self-adjoint
actions therefore gives a bound in both directions by the smaller
of the equation and readout widths.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G} {D : Old (Space S)} {E : Old (Space T)}
  {X U : Space S →+ Space S} {Y Z : Space T →+ Space T}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  (i o : J → I) (k : K → I) {P : Set (I → Space S)}
  [Module ℚ (Space S)] [Module ℚ (Space T)] {q : ℝ}

theorem discounted_rise (he : InAmbient (ambient T) E) (cl : ScalarGenerated.Closed (ambient T) E)
    (l : WithLinear E ℚ) (hz : Admissible E Z) (hy : (ambient T).alg.has (ScalarTerms.graph Y))
    (keep : Preserves E Y) (hq : 1 ≤ q) {Q : Set (Ports J K → Space T)}
    (hQ : E.has Q) {N : Set (J → Space T)} (hn : (ambient T).alg.has N)
    (v : ∀ z ∈ N, assemble 0 z 0 ∈ Q) :
    q * (score (ranked T) Q entry exit sensor Y - score (ranked T) Q entry exit sensor Z) ≤
      (Fintype.card J - rank N) + Fintype.card K * History.curve E Y q := by
  obtain ⟨n,t,ht,rfl⟩ := History.split_length hq
  have a := estimate he hQ hn v cl l hz n
  have d := estimate he hQ hn v cl l hz (n+1)
  have e : rank (select prev '' Signal.trace entry exit sensor Q (n+1)) ≤
      rank (Signal.trace entry exit sensor Q n) :=
    mono (ranks T) (image_has (select_has (ambient T).alg prev)
      (he (Signal.observed entry exit sensor hQ (n+1))))
      (he (Signal.observed entry exit sensor hQ n)) (Signal.shorter entry exit sensor)
  have c := blend_le ht (e.trans a) d
  rw [blend,blend,Nat.cast_succ] at c
  have f := History.per_input hy ht he cl keep (Signal.observed entry exit sensor hQ (n+1))
  rw [profit,charge,blend] at f
  have g := mul_le_mul_of_nonneg_left (Signal.recorded entry exit sensor he hQ (n+1) hy keep)
    (zero_le_one.trans hq)
  linarith only [c,f,g]

theorem fall (hd : InAmbient (ambient S) D) (ld : WithLinear D ℚ)
    (hu : (ambient S).alg.has (ScalarTerms.graph U)) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (he : InAmbient (ambient T) E) (cl : ScalarGenerated.Closed (ambient T) E)
    (l : WithLinear E ℚ) (hz : Admissible E Z) (hy : (ambient T).alg.has (ScalarTerms.graph Y))
    (keep : Preserves E Y) (hb : Perfect b) (r : Reflect b D E)
    (u : Adjoint b U Z) (x : Adjoint b X Y) (hq : 1 ≤ q) (hp : D.has P) :
    q * (score (ranked S) P i o k U - score (ranked S) P i o k X) ≤
      rank (select i '' P) + Fintype.card K * History.curve E Y q := by
  have hQ := transpose_old i o k ld r hp
  have su := score_complement i o k hb u (hd hp) hu hz.graph (he hQ)
  have sx := score_complement i o k hb x (hd hp) hx hy (he hQ)
  have charge := hb.balance (image_has (select_has (ambient S).alg i) (hd hp))
  have a := discounted_rise he cl l hz hy keep hq hQ
    (he (r (ScalarMatrixRules.map_image (select_has D i) hp))) (vertical i o k)
  rw [show (Fintype.card J : ℝ) - rank (perp b (select i '' P)) = rank (select i '' P)
    from sub_eq_of_eq_add charge.symm] at a
  rwa [show score (ranked S) P i o k U - score (ranked S) P i o k X =
    score (ranked T) (transpose i o k b P) entry exit sensor Y -
    score (ranked T) (transpose i o k b P) entry exit sensor Z by linarith only [su,sx]]

theorem symmetric {b : Space S →+ Space S →+ G} (hd : InAmbient (ambient S) D)
    (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
    (hu : Admissible D U) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
    (hb : Perfect b) (r : Reflect b D D) (u : Adjoint b U U) (x : Adjoint b X X)
    (hq : 1 ≤ q) (hp : D.has P) :
    q * |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      rank (select i '' P) + (min (Fintype.card J) (Fintype.card K) : ℕ) * History.curve D X q := by
  rcases le_total (Fintype.card J) (Fintype.card K) with h|h
  · rw [min_eq_left h]
    exact History.observation_bound hd cl hx keep l hu hq hp i o k
  rw [min_eq_right h]
  rcases le_total (score (ranked S) P i o k X) (score (ranked S) P i o k U) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact fall i o k hd l hu.graph hx hd cl l hu hx keep hb r u x hq hp
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact Signal.rise i o k hd cl l hu hx keep hq hp

#print axioms discounted_rise
#print axioms fall
#print axioms symmetric

end Graviterra.ScalarIteration.Negative
end
