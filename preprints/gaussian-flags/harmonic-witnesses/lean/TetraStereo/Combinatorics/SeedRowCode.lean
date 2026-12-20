import TetraStereo.Combinatorics.SeedBase
import TetraStereo.Combinatorics.SeedEmbeddingLaws

/-! Build rows in a single fixed geometry. Slot independence transports
the entire joint cut law, through any finite number of atoms. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection Harmonic MeasureTheory
noncomputable section

def rowCode (n : ℕ) (l : Label) : Code :=
  ∑ j : Fin (n+1), weight n j • point (embed (slot j.val) l)

theorem rowOn {s : Finset ℕ} {l : Label} (h : Supported s l) (n : ℕ) :
    On (inRows (n+1) s) (rowCode n l) := by
  let S := fun j : Fin (n+1) => s.map (slot j.val)
  apply On.mono (s := Finset.univ.biUnion S)
  · intro k hk
    obtain ⟨j,_,a⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,a⟩
  apply onSum
  · exact fun _ _ ne => slotsApart (fun e => ne (Fin.ext e)) _ _
  exact fun j => .scale (HarmonicCopy.weight_nonneg _ _) (.basic (embed_supported _ h))

theorem rowAt (n : ℕ) (l : Label) (p : ℚ) : rowCode n (relevel l p) = rowCode n l := by
  unfold rowCode
  apply Finset.sum_congr rfl
  intro j _
  rw [embed_relevel]
  rfl

theorem rowAction (n : ℕ) (g : Perm) (l : Label) :
    actCode (diagonal (n+1) g) (rowCode n l) = rowCode n (rename g l) := by
  simp only [rowCode,map_sum,map_smul,movePoint]
  exact Finset.sum_congr rfl fun j _ => by rw [diagonal_embed g j.isLt]

variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W] {T : Table U W}
    {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Base
variable (B : Base T)

def μ (s : Bool) := (B.P s).map Prod.fst

instance probμ (s : Bool) : IsProbabilityMeasure (B.μ s) :=
  Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

theorem moments (s : Bool) : Moments (B.μ s) 1 :=
  (antipodeMoments (B.unit s) (B.other s) (B.dist s) (B.first s)).1

def slots {ν : Measure ℝ} {a b : ι → ℝ} (S : ι → Finset ℕ)
    (d : Pairwise fun i j => Disjoint (S i) (S j))
    (f g : ι → Code) (hf : ∀ j, On (S j) (f j)) (hg : ∀ j, On (S j) (g j))
    (h : ∀ j, B.law (f j) (g j) = atom ν (a j) (b j)) :
    Slots T ν a b (B.F (∑ j, f j)) (B.F (∑ j, g j)) where
  law u := B.law (∑ j ∈ u, f j) (∑ j ∈ u, g j)
  empty := by rw [Finset.sum_empty,Finset.sum_empty,B.origin]
  next j u hj := by
    rw [Finset.sum_insert hj,Finset.sum_insert hj,B.add (apartSum d hj)
      (hf j) (hg j) (onSum d hf u) (onSum d hg u),h]
  cuts := B.cuts (onSum d hf _) (onSum d hg _)

def opposite (n j : ℕ) (s : Bool) :
    Slots T (B.μ s) (weight n) (-(weight n))
      (B.F (rowCode n (mark j s 0))) (B.F (rowCode n (mark j (!s) 0))) := by
  let S := fun k : Fin (n+1) => ({j} : Finset ℕ).map (slot k.val)
  have on (b : Bool) (k : Fin (n+1)) :
      On (S k) (weight n k • point (embed (slot k.val) (mark j b 0))) :=
    .scale (HarmonicCopy.weight_nonneg _ _) (.basic
      (embed_supported _ (mark_supported (Finset.mem_singleton_self _) _ _)))
  refine B.slots S (fun _ _ ne => slotsApart (fun e => ne (Fin.ext e)) _ _)
    _ _ (on s) (on (!s)) ?_
  intro k
  rw [embed_mark,embed_mark]
  have dual := B.dual 1 (slot k.val j) s (weight n k) (HarmonicCopy.weight_nonneg _ _)
  rw [rename_one,Equiv.Perm.one_apply,Equiv.Perm.one_apply] at dual
  exact dual.trans (scaledAntipode (B.unit s) (B.other s) (B.dist s) _ _)

#print axioms rowOn
#print axioms rowAction
#print axioms moments
#print axioms slots
#print axioms opposite
end Base
end
end Graviterra.Seed
