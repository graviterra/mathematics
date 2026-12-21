import TetraStereo.Combinatorics.CopyLayoutViews
import TetraStereo.Combinatorics.LossReroute
import TetraStereo.Combinatorics.ProductSum

/-! # One change of placement for all product readings

Choose the permutations before seeing any path. Already at the raw
sample level, the permutations carry every component and every ordered
sum to its counterpart. The two layouts need only agree on which bit
positions coincide, so they may also use overlapping supports.
-/
namespace Graviterra.LossGrid.Join
open Fintype Radix CubeAdapt GridMetric SignedSelection SignedOrbit Passage RankForcing
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S) {ι : Type}
local notation "Y" => Family.series (universeOf h)

theorem turn_sum (g : ℕ → Perm) (F : ι → Sample h) (l : List ι) :
    Sample.turn h g (sampleSum h F l) =
      sampleSum h (fun i => Sample.turn h g (F i)) l := by
  apply Sample.stage_ext h
  intro k
  change GridMetric.relabel h (g k) ((sampleSum h F l).atStage k) = _
  rw [sampleSum_stage,sampleSum_stage]
  induction l with
  | nil => exact (rigid (R := S) ⟨_,h.action (g k)⟩).zero
  | cons i l ih =>
    rw [iter,iter]
    unfold GridMetric.relabel at ih ⊢
    rw [act_add,ih]
    rfl

variable [Fintype ι] (c : Clock) (A : ι → Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (v w : ∀ i k, Fin (c.width k (card (A i))) ↪ ℕ)

theorem relocate_views
    (same : ∀ k i j a b, v i k a = v j k b ↔ w i k a = w j k b) :
    ∃ g : ℕ → Perm, ∀ i {P : ℝ → Setoid (A i)} (p : Path P),
      Sample.turn h g (sample h c (v i) p) = sample h c (w i) p := by
  choose g vis rest using fun k => CopyLayout.views (fun i => v i k) (fun i => w i k) (same k)
  refine ⟨g,fun i P p => Sample.stage_ext h fun k => ?_⟩
  exact reroute h c (v i) (w i) p k (g k) (vis k i) (rest k i)

theorem relocate
    (hv : ∀ k, Pairwise fun i j => Disjoint (Finset.univ.map (v i k)) (Finset.univ.map (v j k)))
    (hw : ∀ k, Pairwise fun i j => Disjoint (Finset.univ.map (w i k)) (Finset.univ.map (w j k))) :
    ∃ σ : Term.rankPermutations (Y).target,
    ∀ {P : ∀ i, ℝ → Setoid (A i)} (p : ∀ i, Path (P i)) (l : List ι),
      act σ ((Y).reading (sampleSum h (fun i => sample h c (v i) (p i)) l)) =
        (Y).reading (sampleSum h (fun i => sample h c (w i) (p i)) l) := by
  have same (k : ℕ) (i j : ι) (a b) : v i k a = v j k b ↔ w i k a = w j k b := by
    by_cases e : i = j
    · subst j
      rw [(v i k).injective.eq_iff,(w i k).injective.eq_iff]
    have sep (t : ∀ i, Fin (c.width k (card (A i))) ↪ ℕ)
        (d : Disjoint (Finset.univ.map (t i)) (Finset.univ.map (t j))) :
        t i a ≠ t j b := fun eq => Finset.disjoint_left.mp d
      (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,eq⟩)
      (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩)
    exact iff_of_false (sep (fun i => v i k) (hv k e)) (sep (fun i => w i k) (hw k e))
  obtain ⟨g,r⟩ := relocate_views h c A v w same
  refine ⟨Sample.action h g,fun {P} p l => ?_⟩
  rw [Sample.action_read,turn_sum]
  simp only [r]

#print axioms turn_sum
#print axioms relocate_views
#print axioms relocate
end
end Graviterra.LossGrid.Join
