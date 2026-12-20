import TetraStereo.Combinatorics.LossGridReading
import TetraStereo.Combinatorics.PassageSeparate

/-! # Exact independence of disjoint alphabets

The tag of a bit may change at every stage. There is no bound on the
number of paths assigned to a tag or on their individual alphabet sizes.
Only finite matrix tests need to share supports before passage.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype
open scoped Classical
noncomputable section
open Radix FrameRoute Filter Topology
variable {A : Type} [Fintype A] {P : ℝ → Setoid A}
open GridMetric RankForcing RankForcing.Table SignedSelection Replication
variable {S : Rules} (h : Output S)
  [Nonempty A] {Q R : ℝ → Setoid A} (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))
open Passage ProbabilityTheory
variable (tag : ℕ → ℕ → ℕ)

def tagged (b : Finset ℕ) : Set (Sample h) :=
  {a | ∀ k, ∃ s : Finset ℕ, (∀ i ∈ s, tag k i ∈ b) ∧ Based s (a.atStage k)}

lemma gather (b : Finset ℕ) (I : Finset (Sample h)) (k : ℕ)
    (ok : ∀ i ∈ I, i ∈ tagged h tag b) :
    ∃ s : Finset ℕ, (∀ i ∈ s, tag k i ∈ b) ∧ ∀ a ∈ I, Based s (a.atStage k) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | insert a I _ ih =>
    obtain ⟨s,hs,x⟩ := ok a (Finset.mem_insert_self _ _) k
    obtain ⟨t,ht,y⟩ := ih fun i hi => ok i (Finset.mem_insert_of_mem hi)
    refine ⟨s ∪ t,fun i hi => (Finset.mem_union.mp hi).elim (hs i) (ht i),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact x.enlarge Finset.subset_union_left
    exact (y i hi).enlarge Finset.subset_union_right

theorem separate : testsSeparate (tagged h tag) := by
  intro b d dis I J a e
  refine Eventually.of_forall fun k => ?_
  obtain ⟨s,hs,x⟩ := gather h tag b I k a
  obtain ⟨t,ht,y⟩ := gather h tag d J k e
  exact ⟨s,t,Finset.disjoint_left.mpr fun i hi hj =>
    Finset.disjoint_left.mp dis (hs i hi) (ht i hj),x,y⟩

local notation "out" => Passage.Family.series (Passage.universeOf h)

theorem independent :
    BoxTerms.Independent (BlockProgram.products (Series.ownCut (belongs (tagged h tag))))
      (out).target ∧
    BoxTerms.Independent (BlockProgram.products (Series.ownReal (belongs (tagged h tag))))
      (out).realRules :=
  ⟨testwise_rational (separate h tag),testwise_real (separate h tag)⟩

theorem member (p : Path P) (b : Finset ℕ)
    (labels : ∀ k i, tag k (u k i) ∈ b) : sample h c u p ∈ tagged h tag b := by
  intro k
  refine ⟨Finset.univ.map (u k),?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    exact labels k i
  exact (((Classical.choice (exists_code p)).package c u).located h (fun _ => 1) k).based

def lane (i : ℕ) (k : ℕ) : Fin (c.width k (card A)) ↪ ℕ :=
  ⟨fun j => Nat.pair i j.val,fun _ _ e => Fin.ext (Nat.pair_eq_pair.mp e).2⟩

theorem in_lane (p : Path P) (i : ℕ) :
    sample h c (lane (A := A) c i) p ∈ tagged h (fun _ j => (Nat.unpair j).1) {i} := by
  apply member
  intro k j
  simp [lane]

theorem gaussian {B : Type} [Fintype B] [Nonempty B] {Y : ℝ → Setoid B}
    (v : ∀ k, Fin (c.width k (card B)) ↪ ℕ) (p : Path P) (q : Path Y) :
    IsGaussian (law (G) (reading h c u p) (reading h c v q)) :=
  arbitrary_pair (sample h c u p) (sample h c v q)

#print axioms separate
#print axioms independent
#print axioms member
#print axioms in_lane
#print axioms gaussian
end
end Graviterra.LossGrid
