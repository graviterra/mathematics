import TetraStereo.Combinatorics.GridPathComplete

/-!
# Cuts on changing blocks

A single local approximant at each stage suffices. Its term may depend
on the stage and the threshold. The block index stays unchanged, so two
such approximating sequences keep their original pointwise disjointness.
When the limit has variance zero, use literal full and empty cuts instead
of taking a limit of the approximating median cuts.
-/
namespace Graviterra.GridMetric
open Filter RankForcing RankForcing.Table SignedOrbit SignedSelection AlphabetPlacement
open scoped Topology NNReal
noncomputable section
variable {S : Rules} {n : ℕ}
local notation "T" => Term.universal S
local notation "D" => Table.seqTable (Term.universal S)

def Moving (b : ℕ → Finset ℕ) (U : (D).family n) :=
  ∃ a : (T).Seq n, (D).realize a = U ∧ ∀ k, BlockProgram.onBlock Supported (b k) (a.val k)

theorem moving_of_limit {b : ℕ → Finset ℕ} {F : ℕ → (D).family n} {U : (D).family n}
    (f : ∀ k, Block (b k) (F k))
    (c : Tendsto (fun k => (D).distance (F k) U) atTop (𝓝 0)) : Moving b U := by
  have near (i : ℕ) : ∃ a : Term Label n, BlockProgram.onBlock Supported (b i) a ∧
      (D).distance ((D).realize ((T).const a)) (F i) < 1 / ((i:ℝ)+1) := by
    obtain ⟨w,r,l⟩ := f i
    obtain ⟨j,hj⟩ := (T).dense w (1 / ((i:ℝ)+1)) (by positivity)
    refine ⟨w.val j,l j,?_⟩
    rw [← r,(D).byCodes]
    exact hj j le_rfl
  choose a localTerm bound using near
  have close : (D).Approaches (fun i => (T).const (a i)) ((D).code U) := by
    intro ε he
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (half_pos he))).and (c.eventually (gt_mem_nhds (half_pos he))))
    refine ⟨k,fun i hi => ((D).dTri _ ((D).code (F i)) _).trans_lt ?_⟩
    rw [← (D).byCodes,← (D).byCodes,(D).realize_code,(D).realize_code]
    exact (add_lt_add ((bound i).trans (hk i hi).1) (hk i hi).2).trans_eq (add_halves ε)
  have stable : (D).Stable (fun i => (T).const (a i)) := by
    apply (D).transfer ((D).const ((D).code U)).property
    intro ε he
    obtain ⟨k,hk⟩ := close ε he
    exact ⟨k,fun i hi => by rw [(D).dSym]; exact hk i hi⟩
  have s : (T).Stable a := by simpa only [Stable,(T).constD] using stable
  let w : (T).Seq n := ⟨a,s⟩
  have dense : (D).Approaches (fun i => (T).const (a i)) w := (T).dense w
  refine ⟨w,?_,localTerm⟩
  rw [← (D).realize_code U]
  exact le_antisymm ((D).orderClosed dense close (Eventually.of_forall fun _ => le_rfl))
    ((D).orderClosed close dense (Eventually.of_forall fun _ => le_rfl))

theorem moving_cut {X : ℕ → Flag (termRank S)} {b : ℕ → Finset ℕ}
    {A : Flag (termRank S)} {v : ℝ≥0} (m : Normal A v) (f : ∀ k, Based (b k) (X k))
    (c : Tendsto (fun n => sq (realized S) (X n) A) atTop (𝓝 0)) (t : ℝ) :
    Moving b (A.cut t) := by
  by_cases hv : v = 0
  · subst v
    rw [(sq_sep _ _ _).mp (gaussianEnergy (realized S) A m)]
    change Moving b (if t ≤ 0 then ⊤ else ⊥ : (D).family 1)
    split
    · exact ⟨(D).all 1,Subtype.ext ((D).representation.top _),fun _ => trivial⟩
    · exact ⟨(D).zero 1,Subtype.ext ((D).representation.bot _),fun _ => trivial⟩
  apply moving_of_limit (F := fun k => (X k).cut t) (fun k => f k t)
  apply ((m.cuts_of_metric hv c).1 t).congr'
  refine Eventually.of_forall fun i => ?_
  change cutGap (X i) A t = (D).distance ((X i).cut t) (A.cut t)
  rw [Table.distance, inf_comm (A.cut t)]
  change (D).size _ + (D).size _ - 2 * (D).size (_ ⊓ _) = _
  ring

#print axioms moving_of_limit
#print axioms moving_cut
end
end Graviterra.GridMetric
