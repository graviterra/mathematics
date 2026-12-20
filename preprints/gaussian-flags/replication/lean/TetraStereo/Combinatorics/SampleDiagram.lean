import TetraStereo.Combinatorics.SampleCopies
import TetraStereo.Combinatorics.DiagramAction

/-! # Exact rank equalities for arbitrary diagrams of samples

The source index set can be infinite. Only the finitely many occurrences
in one matrix test have to be compared at the same stages.
-/
namespace Graviterra.Passage
open Filter Topology GridMetric RankForcing RankForcing.Table SignedSelection
noncomputable section

private lemma eventual_run {U : ℕ → Type} {W : Type*} [AddCommGroup W] [Module ℚ W]
    {κ : Type} {n : ℕ} (T : Table U W) (x y : ℕ → κ → U 1)
    (e : ∀ i, ∀ᶠ k in along, x k i = y k i) (a : Term κ n) :
    ∀ᶠ k in along, T.run (x k) a = T.run (y k) a := by
  induction a with
  | zero | all => exact Eventually.of_forall fun _ => rfl
  | gen i => exact e i
  | meet _ _ l r | join _ _ l r =>
    filter_upwards [l,r] with k u v
    rw [run,run,u,v]
  | push _ _ w | pull _ _ w =>
    filter_upwards [w] with k u
    rw [run,run,u]

namespace Sample
variable {S : SignedSelection.Rules} {h : Output S} {κ : Type}
local notation "Y" => Family.series (universeOf h)
local notation "E" => realized S
local notation "D" => Table.seqTable (Term.universal S)

def SameRanks (f g : κ → Sample h) : Prop :=
    (∀ {n} (a : Term (κ × ℚ) n), (Y).target.r (a.reindex (Prod.map f id)) =
      (Y).target.r (a.reindex (Prod.map g id))) ∧
    (∀ {n} (a : Term (κ × ℝ) n), (Y).realRules.r (a.reindex (Prod.map f id)) =
      (Y).realRules.r (a.reindex (Prod.map g id)))

variable {f g r : κ → Sample h}

theorem SameRanks.trans (p : SameRanks f g) (q : SameRanks g r) : SameRanks f r :=
  ⟨fun a => (p.1 a).trans (q.1 a),fun a => (p.2 a).trans (q.2 a)⟩

theorem from_action (σ : Term.rankPermutations (Y).target)
    (p : ∀ i, act σ ((Y).reading (f i)) = (Y).reading (g i)) : SameRanks f g :=
  ⟨(Y).rational_diagram σ f g p,(Y).real_motion f g ((Y).rational_diagram σ f g p)⟩

theorem from_reading (p : ∀ i, (Y).reading (f i) = (Y).reading (g i)) : SameRanks f g :=
  from_action 1 fun i => (act_one _).trans (p i)

private theorem diagram_lim (f : κ → Sample h) (F : ℕ → κ → Flag (termRank S))
    (e : ∀ i, ∀ᶠ k in along, (Y).used k (f i) = F k i) {n : ℕ} (a : Term (κ × ℚ) n) :
    Tendsto (fun k => (cutRules S (fun i : κ × ℚ => F k i.1) (fun i => i.2)).r a)
      along (𝓝 ((Y).target.r (a.reindex (Prod.map f id)))) := by
  let x := fun k (i : Sample h × ℚ) => (D).code (((Y).used k i.1).cut i.2)
  let y := fun k (i : κ × ℚ) => (D).code ((F k i.1).cut i.2)
  have m := eventual_run (D) (fun k (i : κ × ℚ) => x k (Prod.map f id i)) y
    (fun i => (e i.1).mono fun k v =>
      congrArg (fun A : Flag (termRank S) => (D).code (A.cut i.2)) v) a
  apply (rankLim (Y).stage (a.reindex (Prod.map f id))).congr'
  filter_upwards [m] with k w
  change (D).r ((D).run (x k) (a.reindex (Prod.map f id))) = (D).r ((D).run (y k) a)
  rw [Table.run_reindex,w]

set_option maxHeartbeats 600000 in
theorem from_copies {P : ℕ → Placement}
    (p : ∀ i, ∀ᶠ k in along, Copies (P k) ((f i).atStage k) ((g i).atStage k)) :
    SameRanks f g := by
  classical
  have e := fun i => copies_used (p i)
  let good := fun k i => Copies (P k) ((Y).used k (f i)) ((Y).used k (g i))
  let F := fun k i => if good k i then (Y).used k (f i) else origin (E)
  let G := fun k i => if good k i then (Y).used k (g i) else origin (E)
  have co (k i) : Copies (P k) (F k i) (G k i) := by
    unfold F G
    by_cases d : good k i
    · rw [if_pos d,if_pos d]
      exact d
    rw [if_neg d,if_neg d]
    exact Copies.zero
  have rat {n} (t : Term (κ × ℚ) n) : (Y).target.r (t.reindex (Prod.map f id)) =
      (Y).target.r (t.reindex (Prod.map g id)) := by
    have a := diagram_lim f F (fun i => (e i).mono fun k v => (if_pos v).symm) t
    have b := diagram_lim g G (fun i => (e i).mono fun k v => (if_pos v).symm) t
    exact tendsto_nhds_unique_of_eventuallyEq a b (Eventually.of_forall fun k =>
      cut_replication S (fun i : κ × ℚ => F k i.1) (fun i => G k i.1)
        (fun i => (i.2:ℝ)) h (P := P k) (fun i => co k i.1) t)
  exact ⟨rat,(Y).real_motion f g rat⟩

#print axioms from_action
#print axioms from_reading
#print axioms from_copies
end Sample
end
end Graviterra.Passage
