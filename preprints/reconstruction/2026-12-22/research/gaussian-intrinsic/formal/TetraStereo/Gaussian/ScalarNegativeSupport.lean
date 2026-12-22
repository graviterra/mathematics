import TetraStereo.Gaussian.ScalarNegativeReadout

/-!
# Graviterra — maximal coefficient relations and attainment of the cost

Restrict the opposite response to arithmetic operators. Its old history
hull is the annihilator of the largest supporting row relation at each
length. Consequently the intrinsic allowance is attained, and equals
the ordinary overhead of this restricted opposite response.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain Signal
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G} {D : Old (Space S)} {E : Old (Space T)}
  {K : Type} [Fintype K] {n : ℕ}
  {U : Space S →+ Space S} {Z : Space T →+ Space T}
  {F : Readout S K} {H : Readout T K} {a : ℝ}

def restricted (H : Readout T K) : Readout T K :=
  fun Y => {w | Named (ScalarTerms.graph Y) ∧ w ∈ H Y}

omit [Fintype K] in
theorem restricted_eq (H : Readout T K) {Y : Space T →+ Space T}
    (hy : Named (ScalarTerms.graph Y)) : restricted H Y = H Y := by
  ext w
  exact and_iff_right hy

theorem Related.restrict (r : Related b F H) : Related b F (restricted H) :=
  fun _ _ hx hy h => (restricted_eq _ hy).trans (r _ _ hx hy h)

variable [Module ℚ (Space S)] [Module ℚ (Space T)]
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (he : InAmbient (ambient T) E) (ce : ScalarGenerated.Closed (ambient T) E)
  (hb : Perfect b) (hc : Perfect b.flip) (fwd : Reflect b D E) (rev : Reflect b.flip E D)
  (hf : Presents D F) (r : Related b F H)

include hd hb hc fwd r

omit [Module ℚ (Space S)] in
theorem dual_support {A : Set (Index n K → Space S)} (ha : D.has A) (m : Supports D F A) :
    hull E (restricted H) n ⊆ perp b A := by
  apply least_hull (fwd ha)
  rintro Y ky w ⟨hy,hw⟩
  obtain ⟨X,hx,h⟩ := adjoint hc hy
  have kx : Preserves D X := preserve hd hc hb fwd h ky
  have d : Adjoint b X Y := fun _ _ => (h _ _).symm
  rw [r _ _ hx hy d] at hw
  intro v hv
  rw [evaluated d]
  exact hw _ (m X hx kx ⟨v,hv,rfl⟩)

include he ce rev hf

theorem largest_support (n : ℕ) :
    IsGreatest {A : Set (Index n K → Space S) | D.has A ∧ Supports D F A}
      (perp b.flip (hull E (restricted H) n)) := by
  refine ⟨⟨rev (Signal.named he ce _ _),supported hd he hb hc rev hf r.restrict n⟩,?_⟩
  rintro A ⟨ha,m⟩ v hv w hw
  exact (dual_support hd hb hc fwd r ha m hw) _ hv

variable (hu : Admissible D U) (hz : Named (ScalarTerms.graph Z)) (u : Adjoint b U Z)
include hu hz u

theorem allowance_iff :
    a ∈ allowances D U F ↔
      ∀ n : ℕ, Signal.width E (restricted H) n ≤ a + ((n:ℝ)+1)*rank (restricted H Z) := by
  refine ⟨fun ha m => ?_,allowance_of_bound hd he ce hb hc rev hf r.restrict hu.graph hz u⟩
  obtain ⟨A,p,k,e⟩ := ha m 0 ⟨le_rfl,zero_le_one⟩
  have d := dual_support hd hb hc fwd r p k
  have g := select_has (ambient T).alg (prev (J := K) (n := m+1))
  have z : rank (select prev '' hull E (restricted H) (m+1)) ≤ rank (select prev '' perp b A) :=
    mono (ranks T) (image_has g (he (Signal.named he ce _ _))) (image_has g (hb.named (hd p)))
      (image_mono d)
  rw [Signal.prefix_eq he ce] at z
  rw [credit_formula hb (hd p),charge,blend,← r.restrict.ranks hd hb hf hu.graph hz u] at e
  unfold Signal.width
  linarith only [z,e]

include cl l

theorem exact_allowance :
    overhead E Z (restricted H) ∈ allowances D U F := by
  have eq := fun a => allowance_iff (a := a) hd he ce hb hc fwd rev hf r hu hz u
  obtain ⟨c,hc'⟩ := available_cost hd cl l hu hf
  apply (eq _).mpr
  intro m
  apply sub_le_iff_le_add.mp
  refine le_ciSup (f := fun j : ℕ =>
    Signal.width E (restricted H) j - ((j:ℝ)+1)*rank (restricted H Z)) ⟨c,?_⟩ m
  rintro _ ⟨j,rfl⟩
  exact sub_le_iff_le_add.mpr ((eq _).mp hc' j)

theorem exact_cost :
    cost D U F = overhead E Z (restricted H) := by
  refine le_antisymm (cost_le hd cl l hu hf
    (exact_allowance hd cl l he ce hb hc fwd rev hf r hu hz u)) ?_
  refine le_csInf (available_cost hd cl l hu hf) ?_
  exact fun _ h => overhead_le ((allowance_iff hd he ce hb hc fwd rev hf r hu hz u).mp h)

omit he ce hb hc fwd rev r hz u [Module ℚ (Space T)] in
theorem cost_minimum : IsLeast (allowances D U F) (cost D U F) := by
  let p := Grid.universal_perfect S
  let q := Grid.universal_reverse S
  have e : InAmbient (ambient S) (opposite hd p q l) := inside hd p q l
  have c : ScalarGenerated.Closed (ambient S) (opposite hd p q l) := closed hd p q l cl
  have f : Reflect (Grid.universal S) D (opposite hd p q l) := forward hd p q l
  have g : Reflect (Grid.universal S).flip (opposite hd p q l) D := backward hd p q l
  obtain ⟨Y,hy,d⟩ := adjoint p hu.graph
  obtain ⟨L,_,s⟩ := counterpart hd l e p f hf
  refine ⟨?_,fun _ h => cost_le hd cl l hu hf h⟩
  rw [exact_cost hd cl l e c p q f g hf s hu hy d]
  exact exact_allowance hd cl l e c p q f g hf s hu hy d

#print axioms restricted_eq
#print axioms Related.restrict
#print axioms dual_support
#print axioms largest_support
#print axioms allowance_iff
#print axioms exact_allowance
#print axioms exact_cost
#print axioms cost_minimum

end Graviterra.ScalarIteration.Negative
end
