import TetraStereo.Combinatorics.PassageStreams

/-! # Exact disjoint matrix products on the stream family

A coloring may split the streams into arbitrary classes. Every pair
of finite tests on disjoint sets of colors factors, even for classes
which cannot be distinguished by a common finite prefix length.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication
open scoped NNReal
noncomputable section

variable {S : SignedSelection.Rules} {h : SignedSelection.Output S}
local notation "E" => realized S
local notation "X" => universeOf h
local notation "G" => realized (Series.target (Family.series (universeOf h)))
local notation "readout" => Series.reading (Family.series (universeOf h))

namespace Streams
open SignedOrbit

def colored (color : World → ℕ) (I : Finset ℕ) (a : Sample h) :=
  ∃ w, color w ∈ I ∧ sample h w = a

theorem tested (h : SignedSelection.Output S) (color : World → ℕ) :
    (universeOf h).DisjointTests (colored color) := by
  classical
  intro b c d I J l r
  let dec := Function.invFun (sample h)
  have recover : Function.LeftInverse dec (sample h) :=
    Function.leftInverse_invFun (fun _ _ e => injective h (congrArg (universeOf h).series.reading e))
  have ul (a) (e : a ∈ I) : color (dec a) ∈ b ∧ sample h (dec a) = a := by
    obtain ⟨w,z,f⟩ := (l a e).1
    rw [← f,recover w]
    exact ⟨z,rfl⟩
  have ur (a) (e : a ∈ J) : color (dec a) ∈ c ∧ sample h (dec a) = a := by
    obtain ⟨w,z,f⟩ := (r a e).1
    rw [← f,recover w]
    exact ⟨z,rfl⟩
  have sep : ∀ᶠ k in along, ∀ a ∈ I, ∀ z ∈ J, slot (dec a) k ≠ slot (dec z) k := by
    refine (eventually_all_finset I).mpr fun a ha =>
      (eventually_all_finset J).mpr fun z hz => Eventually.filter_mono refines (separate ?_)
    intro eq
    exact Finset.disjoint_left.mp d (ul a ha).1 (eq.symm ▸ (ur z hz).1)
  filter_upwards [sep] with k u
  let pos (a : Sample h) := slot (dec a) k
  have base (L : Finset (Sample h)) (a : Sample h) (m : a ∈ L) (e : sample h (dec a) = a) :
      Based (L.image pos) ((universeOf h).value k a) := by
    have p : Based (L.image pos) ((sample h (dec a)).atStage k) :=
      basedPrimitive h (mark_supported (Finset.mem_image_of_mem pos m) _ _)
    rw [e] at p
    exact p
  refine ⟨I.image pos,J.image pos,Finset.disjoint_left.mpr ?_,
    fun a m => base _ _ m (ul a m).2,fun z m => base _ _ m (ur z m).2⟩
  intro t it jt
  obtain ⟨a,m,e⟩ := Finset.mem_image.mp it
  obtain ⟨z,n,f⟩ := Finset.mem_image.mp jt
  exact u a m z n (e.trans f.symm)

theorem products (color : World → ℕ) :
    BoxTerms.Independent (BlockProgram.products (Series.ownCut (colored color))) (X).series.target ∧
    BoxTerms.Independent (BlockProgram.products (Series.ownReal (colored color))) (X).series.realRules :=
  ⟨(X).rational_independence _ (tested h color),(X).real_independence _ (tested h color)⟩

theorem standard (w : World) :
    ∀ t, (termRank (X).series.target).r ((readout (sample h w)).cut t) =
      (gaussianReal 0 1).real (Set.Ici t) := by
  have a : sq (G) (readout (sample h w)) (origin (G)) = 1 := by
    apply (X).ordinaryDistance (.read (sample h w)) .zero
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => (unit h (slot w k)).symm)
  intro t
  have m := ((X).series.fit_basic (sample h w)).normal t
  rwa [a,Real.toNNReal_one] at m

#print axioms tested
#print axioms products
#print axioms standard
end Streams
end
end Graviterra.Passage
