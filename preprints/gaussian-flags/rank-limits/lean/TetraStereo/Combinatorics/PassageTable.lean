import TetraStereo.Combinatorics.GridPathHull

/-! # A simultaneous rank limit without fixed bit positions

One filter serves the entire language, which can have uncountably
many letters. No sequence of flags is assumed Cauchy. If a term has
an ordinary limiting rank, that value is forced. -/
namespace Graviterra.Passage
open Filter Topology RankForcing
noncomputable section

abbrev Rules (Λ : Type) := Term.Rules Λ Term.Valid
variable {Λ : Type} (R : ℕ → Rules Λ) {n m : ℕ}

def along : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ)).toFilter

instance : NeBot along := by unfold along; infer_instance

theorem refines : along ≤ atTop := Ultrafilter.of_le _

theorem bounded (T : Rules Λ) (a : Term Λ n) : T.r a ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
  ⟨(T.zero n).symm.le.trans (T.mono (a := .zero n) (b := a) (fun _ => bot_le)),
    (T.mono (a := a) (b := .all n) (fun _ => le_top)).trans_eq (T.norm n)⟩

theorem hasRank (a : Term Λ n) : ∃ r : ℝ, Tendsto (fun i => (R i).r a) along (𝓝 r) := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have h : Set.Icc (0 : ℝ) (n : ℝ) ∈ Ultrafilter.map (fun i => (R i).r a) F :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun i => bounded (R i) a)
  obtain ⟨r,_,l⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨r,l⟩

def rank (a : Term Λ n) := (hasRank R a).choose

lemma rankLim (a : Term Λ n) :
    Tendsto (fun i => (R i).r a) along (𝓝 (rank R a)) := (hasRank R a).choose_spec

def table : Rules Λ where
  r := rank R
  zero k := tendsto_nhds_unique_of_eventuallyEq (rankLim R (.zero k))
    tendsto_const_nhds (Eventually.of_forall fun i => (R i).zero k)
  norm k := tendsto_nhds_unique_of_eventuallyEq (rankLim R (.all k))
    tendsto_const_nhds (Eventually.of_forall fun i => (R i).norm k)
  mono := by
    intro k a b e
    exact le_of_tendsto_of_tendsto (rankLim R a) (rankLim R b)
      (Eventually.of_forall fun i => (R i).mono e)
  modular a b := tendsto_nhds_unique_of_eventuallyEq
    ((rankLim R (.meet a b)).add (rankLim R (.join a b)))
    ((rankLim R a).add (rankLim R b))
    (Eventually.of_forall fun i => (R i).modular a b)
  matrix t a b := tendsto_nhds_unique_of_eventuallyEq
    ((rankLim R (.join (.push t a) b)).sub (rankLim R b))
    ((rankLim R a).sub (rankLim R (.meet a (.pull t b))))
    (Eventually.of_forall fun i => (R i).matrix t a b)

theorem ordinary (a : Term Λ n) {r : ℝ}
    (l : Tendsto (fun i => (R i).r a) atTop (𝓝 r)) : (table R).r a = r :=
  tendsto_nhds_unique (rankLim R a) (l.mono_left refines)

theorem same (a : Term Λ n) (b : Term Λ m)
    (l : Tendsto (fun i => (R i).r a - (R i).r b) atTop (𝓝 0)) :
    (table R).r a = (table R).r b :=
  sub_eq_zero.mp (tendsto_nhds_unique ((rankLim R a).sub (rankLim R b)) (l.mono_left refines))

theorem product {k : ℕ} (a : Term Λ n) (b : Term Λ m) (d : Term Λ k)
    (l : Tendsto (fun i => (R i).r d - (R i).r a * (R i).r b) atTop (𝓝 0)) :
    (table R).r d = (table R).r a * (table R).r b :=
  sub_eq_zero.mp (tendsto_nhds_unique ((rankLim R d).sub ((rankLim R a).mul (rankLim R b)))
    (l.mono_left refines))

#print axioms hasRank
#print axioms table
#print axioms ordinary
#print axioms same
#print axioms product
end
end Graviterra.Passage
