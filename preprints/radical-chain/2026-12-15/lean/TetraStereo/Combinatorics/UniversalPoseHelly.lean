import TetraStereo.Combinatorics.UniversalPoseParallel
import TetraStereo.Combinatorics.UniversalPoseSkew
import TetraStereo.Combinatorics.UniversalPoseClosure

/-! # At a fixed positive margin three poses suffice, even with moving axes

An arbitrary index can include any number of different sites in each
conformation. No independence, compactness or finiteness is assumed.
-/
namespace TetraStereo.Combinatorics.Universal.Pose
open HexagonStrip Twist
open scoped InnerProductSpace

variable {P : Type} {a : P → V} {r : P → Fin 4 → V} {t : ℝ}

theorem TripleFit.pairs (f : TripleFit a r t) : PairwiseFit a r t := by
  intro p q
  obtain ⟨m,x,y,_⟩ := f p q p
  exact ⟨m,x,y⟩

theorem PairwiseFit.nonzero (f : PairwiseFit a r t) (i : P) :
    a i ≠ 0 ∧ ∀ j, r i j ≠ 0 := by
  obtain ⟨m,x,_⟩ := f i i
  exact ⟨x.1,((fits_iff ..).mp x).2.1⟩

theorem parallel_pairs (p : P) (par : ∀ i, cp (a p) (a i) = 0)
    (orth : ∀ i j, ⟪a i,r i j⟫_ℝ = 0) (h : 1/4 < t)
    (f : PairwiseFit a r t) : Common a r t := by
  letI : Nonempty P := ⟨p⟩
  have nz (i) := (f.nonzero i).1
  have nr (i : P × Fin 4) := (f.nonzero i.1).2 i.2
  refine (parallel_iff par).mpr ⟨nz,nz p,nr,?_⟩
  apply (indexed_pairs (U := fun i : P × Fin 4 => unit (r i.1 i.2)) (nz p)
    (fun i => normUnit (nr i)) (fun i => orthUnit (orth_pool nz par orth i.1 i.2)) h).mpr
  intro i j
  obtain ⟨m,x,y⟩ := f i.1 j.1
  have g : Align (a i.1) ![unit (r i.1 i.2), unit (r j.1 j.2)] t := by
    refine ⟨m,x.2.1,x.norm,?_⟩
    intro k
    fin_cases k
    · exact ((fits_iff ..).mp x).2.2.2.2 i.2
    exact ((fits_iff ..).mp y).2.2.2.2 j.2
  exact (g.pairs (by intro k; fin_cases k; exact normUnit (nr i); exact normUnit (nr j)) 0 1).2

theorem three (orth : ∀ i j, ⟪a i,r i j⟫_ℝ = 0) (h : 0 < t) :
    Common a r t ↔ TripleFit a r t := by
  constructor
  · rintro ⟨m,x⟩ i j k
    exact ⟨m,x i,x j,x k⟩
  intro f
  by_cases sk : ∃ i j, cp (a i) (a j) ≠ 0
  · obtain ⟨i,j,e⟩ := sk
    exact skew e f
  push Not at sk
  cases isEmpty_or_nonempty P with
  | inl e => exact ⟨0,fun i => isEmptyElim i⟩
  | inr e =>
    obtain ⟨p⟩ := e
    letI : Nonempty P := ⟨p⟩
    have nz (i) := (f.pairs.nonzero i).1
    have nr (i : P × Fin 4) := (f.pairs.nonzero i.1).2 i.2
    refine (parallel_iff (sk p)).mpr ⟨nz,nz p,nr,?_⟩
    apply (indexed_triples (U := fun i : P × Fin 4 => unit (r i.1 i.2)) (nz p)
      (fun i => normUnit (nr i)) (fun i => orthUnit (orth_pool nz (sk p) orth i.1 i.2)) h).mpr
    intro i j k
    obtain ⟨m,x,y,z⟩ := f i.1 j.1 k.1
    refine ⟨m,orth_parallel (nz i.1) (sk i.1 p) x.2.1,x.norm,?_⟩
    intro l
    fin_cases l
    · exact ((fits_iff ..).mp x).2.2.2.2 i.2
    · exact ((fits_iff ..).mp y).2.2.2.2 j.2
    exact ((fits_iff ..).mp z).2.2.2.2 k.2

assert_kernel_only parallel_pairs
assert_kernel_only three
end TetraStereo.Combinatorics.Universal.Pose
