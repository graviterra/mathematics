import TetraStereo.Gaussian.ScalarRealBracket
import TetraStereo.Gaussian.ScalarRealTwelve

/-!
# Graviterra — both simultaneous extremizers live on the same twelve copies

The bracket bounds every eligible marked system with these integer samples.
One pair of invertible, vector-conjugate Gaussian operators attains both
bounding functions globally. The largest discrepancy is 1/5 at 12/5.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Hat ScalarTerms ScalarTable ScalarChain RealDegree.Bracket
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (keep : Preserves D X) (hu : Admissible D U)
include hd cl l hx keep hu

theorem rate_from_three (two : potential D X 1 = 0) (mid : potential D X 2 = 1/2)
    (four : potential D X 3 = 4/3) : ScalarIteration.rate D X ∈ Icc (5/12:ℝ) (1/2) := by
  have a := (integer hd cl hx keep l 1).trans two
  have b := (integer hd cl hx keep l 2).trans mid
  have c := (integer hd cl hx keep l 3).trans four
  norm_num at a b c
  exact RealDegree.Bracket.rate (profile hd cl keep) a b c (cutoff hd cl hx keep l hu)

theorem bracket (h : potential D X = grid) :
    ScalarIteration.rate D X ∈ Icc (5/12:ℝ) (1/2) ∧
    ∀ x, RealDegree.Bracket.low x ≤ curve D X x ∧ curve D X x ≤ high x :=
  forced (profile hd cl keep) (fun n => (integer hd cl hx keep l n).trans (congrFun h n))
    (cutoff hd cl hx keep l hu)

#print axioms rate_from_three
#print axioms bracket

end Graviterra.ScalarIteration.History

namespace Graviterra.Gaussian.Cycle.Twelve

open Set Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration ScalarIteration.History
  RealDegree.Bracket
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "D" => shared 11 u hu
local notation "X₁" => tripleAction u hu a₁ b₁
local notation "X₂" => tripleAction u hu a₂ b₂

variable [Module ℚ (V (Copies 11) u hu)]

theorem extremes : curve D X₁ = RealDegree.Bracket.low ∧ curve D X₂ = high := by
  let h := raw 11 u hu
  constructor
  · funext q
    rcases le_total q 1 with b|b
    · rw [vanish («D» := D) h.inside h.closed (triple_keep 11 u hu a₁ b₁) q b,RealDegree.Bracket.low,
        max_eq_right (by linarith only [b] : q*(5/6)-2 ≤ 0)]
    rw [(concrete 11 u hu a₁ b₁ apart₁).real_formula («D» := D) h.inside h.closed h.linear
      (triple_keep 11 u hu a₁ b₁) b,a₁_value,b₁_value,RealDegree.Bracket.low]
    rcases le_total (q*(5/12)-1) 0 with c|c
    · rw [max_eq_right c,max_eq_right (by linarith only [c] : q*(5/6)-2 ≤ 0),zero_add]
    rw [max_eq_left c,max_eq_left (by linarith only [c] : 0 ≤ q*(5/6)-2)]
    ring
  funext q
  rcases le_total q 1 with b|b
  · rw [vanish («D» := D) h.inside h.closed (triple_keep 11 u hu a₂ b₂) q b,high,
      max_eq_right (by linarith only [b] : q*(1/2)-1 ≤ 0),
      max_eq_right (by linarith only [b] : q*(1/3)-1 ≤ 0),zero_add]
  rw [(concrete 11 u hu a₂ b₂ apart₂).real_formula («D» := D) h.inside h.closed h.linear
    (triple_keep 11 u hu a₂ b₂) b,a₂_value,b₂_value,high]

theorem full_grid : potential D X₁ = grid ∧ potential D X₂ = grid := by
  let h := raw 11 u hu
  rw [← identical u hu]
  have e : potential D X₁ = grid := by
    funext n
    rw [← integer («D» := D) h.inside h.closed (triple_graph u hu a₁ b₁)
      (triple_keep 11 u hu a₁ b₁) h.linear,(extremes u hu).1,grid]
  exact ⟨e,e⟩

theorem gap (q : ℝ) :
    curve D X₂ q - curve D X₁ q ≤ 1/5 ∧ (curve D X₂ q - curve D X₁ q = 1/5 ↔ q = 12/5) := by
  rw [(extremes u hu).1,(extremes u hu).2]
  exact widest q

#print axioms extremes
#print axioms full_grid
#print axioms gap

end Graviterra.Gaussian.Cycle.Twelve
end
