import TetraStereo.Gaussian.ScalarNegativeSignals
import TetraStereo.Gaussian.ScalarNegativeLaw

/-!
# Graviterra — an intrinsic cost for loss of readout rank

A coefficient relation supports a readout if all arithmetic preserving
substitutions evaluate into that readout. For every length, compare
the largest admitted row rank with the reference rank times the length.
The least uniform allowance depends only on the readout function.
A dual history hull supplies the required coefficient relations.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain Signal
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G} {D : Old (Space S)} {E : Old (Space T)}
  {K : Type} [Fintype K] {n : ℕ}
  {U X : Space S →+ Space S} {Z : Space T →+ Space T}
  {F : Readout S K} {H : Readout T K} {a : ℝ}

def Supports (D : Old (Space S)) (F : Readout S K) (A : Set (Index n K → Space S)) :=
  ∀ X : Space S →+ Space S, Named (ScalarTerms.graph X) → Preserves D X →
    polynomial X n '' A ⊆ F X

def allowances (D : Old (Space S)) (U : Space S →+ Space S) (F : Readout S K) : Set ℝ :=
  {a | ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1, ∃ A : Set (Index (n+1) K → Space S),
    D.has A ∧ Supports D F A ∧
    ((n:ℝ)+1+t)*rank (F U) - (rank A - (1-t)*rank (select last '' A)) ≤ a}

def cost (D : Old (Space S)) (U : Space S →+ Space S) (F : Readout S K) :=
  sInf (allowances D U F)

omit [Fintype K] in
theorem intrinsic {F' : Readout S K} (h : ∀ X : Space S →+ Space S, Named (ScalarTerms.graph X) → Preserves D X →
    F X = F' X) (hu : Admissible D U) :
    cost D U F = cost D U F' := by
  have e : ∀ {m : ℕ} (A : Set (Index m K → Space S)), Supports D F A ↔ Supports D F' A := by
    intro m A
    exact ⟨fun r X hx k => (h X hx k) ▸ r X hx k,fun r X hx k => (h X hx k).symm ▸ r X hx k⟩
  simp only [cost,allowances,e,h U hu.graph hu.keep]

theorem credit_formula (hb : Perfect b) {A : Set (Index (n+1) K → Space S)} (ha : Named A)
    (t : ℝ) :
    rank A - (1-t)*rank (select last '' A) =
      ((n:ℝ)+1+t) * Fintype.card K - charge t (perp b A) := by
  have j := hb.named ha
  have p := hb.balance ha
  have q := hb.balance (image_has (select_has (ambient S).alg last) ha)
  have k : rank (perp b A) = rank (select prev '' perp b A) + rank (fibre (perp b A)) :=
    nullity (ranks T) (select_has (ambient T).alg prev) j
  rw [terminal_rank j,dual_terminal] at k
  rw [charge,blend,eq_sub_of_add_eq k.symm,eq_sub_of_add_eq' q]
  simp only [Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_succ] at p
  linarith only [p]

variable [Module ℚ (Space S)] [Module ℚ (Space T)]
  (hd : InAmbient (ambient S) D) (he : InAmbient (ambient T) E)
  (ce : ScalarGenerated.Closed (ambient T) E)
  (hb : Perfect b) (hc : Perfect b.flip) (rev : Reflect b.flip E D)
  (hf : Presents D F) (r : Related b F H)

include hd he ce hb hc rev hf r

omit ce [Module ℚ (Space T)] in
theorem supported (n : ℕ) :
    Supports D F (perp b.flip (hull E H n)) := by
  intro X hx k
  obtain ⟨Y,hy,h⟩ := adjoint hb hx
  have ky : Preserves E Y := preserve he hb hc rev h k
  rintro _ ⟨v,hv,rfl⟩
  rw [← double hb hc (output_named hd hf hx)]
  intro w hw
  rw [← r _ _ hx hy h] at hw
  change ∑ i, b (polynomial X n v i) (w i) = 0
  rw [← evaluated h]
  exact hv _ (realized ky hw)

variable (hu : Named (ScalarTerms.graph U)) (hz : Named (ScalarTerms.graph Z))
  (u : Adjoint b U Z)
include hu hz u

omit [Module ℚ (Space T)] in
theorem allowance_of_bound
    (bound : ∀ n : ℕ, Signal.width E H n ≤ a + ((n:ℝ)+1) * rank (H Z)) :
    a ∈ allowances D U F := by
  intro m t ht
  let A := perp b.flip (hull E H (m+1))
  have ha : D.has A := rev (Signal.named he ce H _)
  refine ⟨A,ha,supported hd he hb hc rev hf r _,?_⟩
  have c := blend_le ht (bound m) (bound (m+1))
  rw [Nat.cast_succ] at c
  have e : perp b A = hull E H (m+1) := double hc hb (he (Signal.named he ce H _))
  rw [credit_formula hb (hd ha),e,charge,Signal.prefix_eq he ce,blend]
  rw [← r.ranks hd hb hf hu hz u]
  unfold blend Signal.width at c
  linarith only [c]

theorem dual_allowance (l : WithLinear E ℚ) (hz' : Admissible E Z) (hH : Presents E H) :
    overhead E Z H ∈ allowances D U F :=
  allowance_of_bound hd he ce hb hc rev hf r hu hz u (spending he ce l hz' hH)

#print axioms intrinsic
#print axioms credit_formula
#print axioms supported
#print axioms allowance_of_bound
#print axioms dual_allowance

end Graviterra.ScalarIteration.Negative
end
