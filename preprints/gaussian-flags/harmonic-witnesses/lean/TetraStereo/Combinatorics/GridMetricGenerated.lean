import TetraStereo.Combinatorics.GridMetricWholePair
import TetraStereo.Combinatorics.SeedSelection

/-! Every pair from the finite expression language has a joint
Gaussian rank law. No requirement on a common placement, common
bracketing or independence of the two expressions. -/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedOrbit SignedSelection ProbabilityTheory
noncomputable section
variable {S : Rules} {h : Output S} {A B : Flag (termRank S)}
local notation "G" => realized S

inductive Generated (h : Output S) : Flag (termRank S) → Prop
  | zero : Generated h (origin (G))
  | basic (l : Label) : Generated h (primitiveFlag h l)
  | scaled {A c} : Generated h A → 0 ≤ c → Generated h (scale (G) c A)
  | add {A B} : Generated h A → Generated h B → Generated h (plus (G) A B)

theorem Generated.finite (x : Generated h A) :
    ∃ s : Finset ℕ, ∀ t : Finset ℕ, s ⊆ t → ∀ T : Twin t, Form h T.place (0 : Fin 1) A := by
  induction x with
  | zero => exact ⟨∅,fun _ _ _ => .zero⟩
  | basic l =>
    obtain ⟨s,hs⟩ := supported_exists l
    exact ⟨s,fun _ u _ => .basic (l := l) rfl (supported_mono u hs)⟩
  | scaled _ p ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨s,fun t u T => .scaled (hs t u T) p⟩
  | add _ _ i j =>
    obtain ⟨s,u⟩ := i
    obtain ⟨t,v⟩ := j
    exact ⟨s ∪ t,fun b e T => .add (u b (Finset.subset_union_left.trans e) T)
      (v b (Finset.subset_union_right.trans e) T)⟩

theorem generatedGaussian (x : Generated h A) (y : Generated h B) :
    IsGaussian (law (G) A B) := by
  obtain ⟨s,u⟩ := x.finite
  obtain ⟨t,v⟩ := y.finite
  obtain ⟨b,g,d,i,r,m⟩ := fresh (s ∪ t)
  let T : Twin (s ∪ t) := ⟨b,g,d,i,r,m⟩
  exact wholeGaussian h T (u _ Finset.subset_union_left T).whole
    (v _ Finset.subset_union_right T).whole

theorem generatedCenter (x : Generated h A) : average A = 0 := by
  induction x with
  | zero => exact center_origin _
  | basic l => exact center_primitive h l
  | scaled _ _ e => exact center_scale e _
  | add _ _ u v => rw [average_add,u,v,add_zero]

/-- The conclusion concerns pairs in one fixed table. It does not
prescribe a classical joint distribution of the full family. -/
theorem fromFixedGeometry {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
    {T : Table U W} (seed : Seed.Base T) :
    ∃ S : Rules, ∃ h : Output S, Pairs S ∧ (∀ s, total h s 1 = total h s gate) ∧
      ∀ A B : Flag (termRank S), Generated h A → Generated h B →
        IsGaussian (law (realized S) A B) := by
  obtain ⟨S,h,p,e⟩ := seed.selected
  exact ⟨S,h,p,e,fun _ _ a b => generatedGaussian a b⟩

#print axioms Generated.finite
#print axioms generatedGaussian
#print axioms generatedCenter
#print axioms fromFixedGeometry
end
end Graviterra.GridMetric
