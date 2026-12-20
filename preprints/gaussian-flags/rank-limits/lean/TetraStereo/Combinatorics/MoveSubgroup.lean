import TetraStereo.Combinatorics.MoveGap

/-! # Finite simultaneous approximability forms a subgroup

There is no homomorphism assumption on the actions chosen at a stage.
They need agree only asymptotically on each prescribed finite family.
-/
namespace Graviterra.Passage.Series
open Filter Topology RankForcing RankForcing.Table GridMetric
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  {X : Series h ι} {L : Filter ℕ} {i j z : ι} {σ τ : ℕ → Term.rankPermutations S}
local notation "G" => realized S

theorem Moves.inverse (a : X.Moves L σ i j) :
    X.Moves L (fun k => (σ k)⁻¹) j i := by
  unfold Moves at *
  apply a.congr'
  refine Eventually.of_forall fun k => ?_
  have e : sq (G) (act (σ k) (X.value k i))
      (act (σ k) (act (σ k)⁻¹ (X.value k j))) =
    sq (G) (X.value k i) (act (σ k)⁻¹ (X.value k j)) := (rigid _).iso _ _
  rw [← act_mul,mul_inv_cancel,act_one,sq_symm] at e
  exact e

theorem Moves.then_move (a : X.Moves L σ i j) (b : X.Moves L τ j z) :
    X.Moves L (fun k => τ k * σ k) i z := by
  have f : Tendsto (fun k => sq (G) (X.value k z) (X.value k z)) L (𝓝 0) := by
    simp only [sq_same]
    exact tendsto_const_nhds
  refine sq_perturb (G) le_rfl b f ?_
  unfold Moves at a
  apply a.congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [act_mul]
  exact ((rigid (τ k)).iso (X.value k j) (act (σ k) (X.value k i))).symm

variable (X L)

def movesGroup : Subgroup (Equiv.Perm ι) where
  carrier := {g | ∀ I : Finset ι, ∃ σ, ∀ i ∈ I, X.Moves L σ i (g i)}
  one_mem' := by
    intro I
    refine ⟨fun _ => 1,fun i _ => ?_⟩
    simp only [Moves,Equiv.Perm.one_apply,act_one,sq_same]
    exact tendsto_const_nhds
  mul_mem' := by
    intro g f mg mf I
    obtain ⟨σ,u⟩ := mf I
    obtain ⟨τ,v⟩ := mg (I.map f.toEmbedding)
    exact ⟨_,fun i hi => (u i hi).then_move (v (f i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩))⟩
  inv_mem' := by
    intro g mg I
    obtain ⟨σ,u⟩ := mg (I.map g.symm.toEmbedding)
    refine ⟨fun k => (σ k)⁻¹,fun i hi => ?_⟩
    have e := (u (g.symm i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)).inverse
    rwa [g.apply_symm_apply] at e

theorem global_move (g : Equiv.Perm ι) (σ : ℕ → Term.rankPermutations S)
    (m : ∀ i, X.Moves L σ i (g i)) : g ∈ X.movesGroup L :=
  fun _ => ⟨σ,fun i _ => m i⟩

theorem change_filter {K : Filter ℕ} (le : K ≤ L) :
    X.movesGroup L ≤ X.movesGroup K := by
  intro g hg I
  obtain ⟨σ,p⟩ := hg I
  exact ⟨σ,fun i hi => (p i hi).mono_left le⟩

#print axioms Moves.inverse
#print axioms Moves.then_move
#print axioms movesGroup
#print axioms global_move
#print axioms change_filter
end
end Graviterra.Passage.Series
