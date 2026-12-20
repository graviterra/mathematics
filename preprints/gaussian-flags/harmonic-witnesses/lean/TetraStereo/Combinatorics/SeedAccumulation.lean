import TetraStereo.Combinatorics.SeedBase

/-! Build the accumulator of cuts by adding disjoint components one at
a time. Equality of component flags is enough to replace a whole sum.
No additivity on overlapping supports enters either result. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit CopyGrid
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Table U W}

theorem Base.accumulate {ι : Type} [DecidableEq ι] (B : Base T) (x : Label → U 1)
    (X : ι → Axis Label) (a : ι → Code) (S : ι → Finset ℕ)
    (d : Pairwise fun i j => Disjoint (S i) (S j)) (h : ∀ i, On (S i) (a i))
    (r : ∀ i (p : ℚ), T.run x (X i p) = B.F (a i) p)
    (l : List ι) (hl : l.Nodup) {u : Code} {s : Finset ℕ} (hu : On s u)
    (hd : ∀ i ∈ l, Disjoint s (S i)) :
    Steps T x (B.F (u + ∑ i ∈ l.toFinset, a i)) (l.map X) (B.F u) := by
  induction l generalizing u s with
  | nil =>
    rw [List.toFinset_nil,Finset.sum_empty,add_zero,List.map_nil]
    exact .done (B.anti hu)
  | cons j l ih =>
    obtain ⟨nj,nd⟩ := List.nodup_cons.mp hl
    have hj : j ∉ l.toFinset := by simpa using nj
    have dj := hd j List.mem_cons_self
    rw [List.toFinset_cons,Finset.sum_insert hj,← add_assoc,List.map_cons]
    refine .step (G := B.F (u + a j)) (fun p q => ?_)
      (ih nd (.add dj hu (h j)) ?_)
    · rw [r]; exact B.sum dj hu (h j) p q
    · intro i hi
      exact Finset.disjoint_union_left.mpr ⟨hd i (List.mem_cons_of_mem _ hi),
        d (show j ≠ i by rintro rfl; contradiction)⟩

theorem Base.total {q : ℕ} (B : Base T) (x : Label → U 1) (X : Fin q → Axis Label)
    (a : Fin q → Code) (S : Fin q → Finset ℕ)
    (d : Pairwise fun i j => Disjoint (S i) (S j)) (h : ∀ i, On (S i) (a i))
    (r : ∀ i (p : ℚ), T.run x (X i p) = B.F (a i) p) :
    Total T x (List.ofFn X) (B.F (∑ i, a i)) := by
  refine ⟨B.F 0,B.full,?_⟩
  have f := B.accumulate x X a S d h r (List.ofFn (id : Fin q → Fin q))
    (List.nodup_ofFn.mpr Function.injective_id) (.zero ∅) (by simp)
  have e : (List.ofFn (id : Fin q → Fin q)).toFinset = Finset.univ := by
    ext i
    simp [List.mem_ofFn]
  rwa [e,List.map_ofFn,Function.comp_id,zero_add] at f

theorem Base.sumCongr {ι : Type} [Fintype ι] (B : Base T) (S : ι → Finset ℕ)
    (d : Pairwise fun i j => Disjoint (S i) (S j)) (a b : ι → Code)
    (ha : ∀ i, On (S i) (a i)) (hb : ∀ i, On (S i) (b i))
    (eq : ∀ i, B.F (a i) = B.F (b i)) :
    B.F (∑ i, a i) = B.F (∑ i, b i) := by
  classical
  have same (v : Finset ι) : B.F (∑ i ∈ v, a i) = B.F (∑ i ∈ v, b i) := by
    induction v using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty]
    | @insert j v hj ih =>
      have sep := apartSum d hj
      rw [Finset.sum_insert hj,Finset.sum_insert hj,
        B.plus_eq sep (ha j) (onSum d ha v), B.plus_eq sep (hb j) (onSum d hb v),eq,ih]
  exact same _

#print axioms Base.accumulate
#print axioms Base.total
#print axioms Base.sumCongr
end
end Graviterra.Seed
