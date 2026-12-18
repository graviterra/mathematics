import TetraStereo.Combinatorics.Resolution
import TetraStereo.Combinatorics.Spectator

/-! From simultaneous signed score displays to the uniform cost bound.
Scores in a dimension N space are divided by √N, so squared norms
and covariances are sums over basis positions. -/
namespace Graviterra.SignedFrames
noncomputable section
open Module SignedRank Spectator Resolution
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {b : Basis ι ℝ V} {c : Basis κ ℝ V} {p q : Flag V}
  {x : ι → ℝ} {y : κ → ℝ}

omit [Fintype ι] [Fintype κ] in
theorem support (a : Shows b p x) (d : Shows c p y) (i : ι) (j : κ)
    (h : j ∈ (c.repr (b i)).support) : x i ≤ y j := by
  rw [a.score,d.score]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (p.hw _)
  by_cases e : i ∈ a.cut t
  · have he : b i ∈ p.U t := by
      rw [a.spans]
      exact Submodule.subset_span ⟨i,e,rfl⟩
    rw [d.spans,Basis.mem_span_image] at he
    simp [e,show j ∈ d.cut t from he h]
  simp [e]
  split <;> norm_num

omit [Fintype ι] [Fintype κ] in
theorem bin_incl (a : Shows b p x) (a' : Shows b q (fun i => -x i))
    (d : Shows c p y) (d' : Shows c q (fun i => -y i)) (z : ℝ) :
    Submodule.span ℝ (b '' {i | x i = z}) ≤ Submodule.span ℝ (c '' {j | y j = z}) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  change b i ∈ Submodule.span ℝ (c '' {j | y j = z})
  rw [Basis.mem_span_image]
  intro j hj
  exact (le_antisymm (neg_le_neg_iff.mp (support a' d' i j hj)) (support a d i j hj)).trans hi

omit [Fintype ι] [Fintype κ] in
theorem sameBin (a : Shows b p x) (a' : Shows b q (fun i => -x i))
    (d : Shows c p y) (d' : Shows c q (fun i => -y i)) (z : ℝ) :
    Submodule.span ℝ (b '' {i | x i = z}) = Submodule.span ℝ (c '' {j | y j = z}) :=
  le_antisymm (bin_incl a a' d d' z) (bin_incl d d' a a' z)

/-- The score lists, ordered by ascending cuts, are negatives in
reverse order. No relation on the subspaces is included here. -/
structure Mirror (p q : Flag V) where
  rev : Fin p.levels ≃ Fin q.levels
  anti : Antitone rev
  jump : ∀ j, q.w (rev j) = p.w j
  pos : ∀ j, 0 < p.w j
  offset : p.offset + q.offset = -(∑ i, p.w i)

omit [Fintype ι] in
theorem nested (a : Shows b p x) {i j} (h : i ≤ j) (r : ι)
    (e : r ∈ a.cut i) : r ∈ a.cut j := by
  have z : b r ∈ p.U i := by rw [a.spans]; exact Submodule.subset_span ⟨r,e,rfl⟩
  have u := p.hu h z
  rw [a.spans,Basis.self_mem_span_image] at u
  exact u

omit [Fintype ι] in
theorem oppositeCuts (m : Mirror p q) (a : Shows b p x) (d : Shows b q (fun i => -x i))
    (j : Fin p.levels) (r : ι) : r ∈ d.cut (m.rev j) ↔ r ∉ a.cut j := by
  let f := fun i => p.w i * (if r ∈ a.cut i then 1 else 0) +
    p.w i * (if r ∈ d.cut (m.rev i) then 1 else 0)
  have sum : ∑ i, f i = ∑ i, p.w i := by
    have g := d.score r
    rw [← Equiv.sum_comp m.rev] at g
    simp only [m.jump] at g
    unfold f
    rw [Finset.sum_add_distrib]
    linarith [a.score r,m.offset]
  constructor
  · intro h k
    have l (i) : p.w i ≤ f i := by
      rcases le_total i j with e|e
      · simp [f,nested d (m.anti e) r h]
        split <;> simp [p.hw]
      · simp [f,nested a e r k]
        split <;> simp [p.hw]
    exact (Finset.sum_lt_sum (s := Finset.univ) (fun i _ => l i)
      ⟨j,Finset.mem_univ _,by simp [f,h,k,m.pos]⟩).ne sum.symm
  · intro k
    by_contra h
    have l (i) : f i ≤ p.w i := by
      rcases le_total i j with e|e
      · have h' : r ∉ a.cut i := fun hi => k (nested a e r hi)
        simp [f,h']
        split <;> simp [p.hw]
      · have h' : r ∉ d.cut (m.rev i) := fun hi => h (nested d (m.anti e) r hi)
        simp [f,h']
        split <;> simp [p.hw]
    exact (Finset.sum_lt_sum (s := Finset.univ) (fun i _ => l i)
      ⟨j,Finset.mem_univ _,by simp [f,h,k,m.pos]⟩).ne sum

omit [Fintype ι] in
theorem split (m : Mirror p q) (a : Shows b p x) (d : Shows b q (fun i => -x i))
    (j : Fin p.levels) : IsCompl (p.U j) (q.U (m.rev j)) := by
  rw [a.spans,d.spans]
  constructor
  · rw [disjoint_iff,meet]
    have e : (a.cut j ∩ d.cut (m.rev j)) = ∅ := by
      ext r
      simp [oppositeCuts m a d]
    rw [e]
    simp
  · rw [codisjoint_iff,← Submodule.span_union,← Set.image_union]
    have e : (a.cut j : Set ι) ∪ (d.cut (m.rev j) : Set ι) = Set.univ := by
      ext r
      simp [oppositeCuts m a d]
      exact Classical.em _
    rw [e,Set.image_univ,b.span_eq]

def dual (m : Mirror p q) (a : Shows b p x) (d : Shows b q (fun i => -x i)) : Opposite p q :=
  ⟨m.rev,m.jump,m.offset,split m a d⟩


/-- Cyclic lines i,i+1,i+3. The pair on each line is indexed
by the point left out. There are four possible spectators. -/
def fst (i : Fin 7) (j : Fin 3) : Fin 7 := ![i+1,i+3,i] j
def snd (i : Fin 7) (j : Fin 3) : Fin 7 := ![i+3,i,i+1] j
def outside (i : Fin 7) (r : Fin 4) : Fin 7 := ![i+2,i+4,i+5,i+6] r

abbrev Triples (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Fin 7 → Fin 4 → Fin 3 → Flag V

/-- One signed frame display. The positive pair is a,b, the spectator
is s, and its opposite negative flag has score -s. Only the moments
used in the proof are requested. -/
structure Frame (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (p q s u w t : Flag V) where
  base : Basis (Fin (finrank ℝ V)) ℝ V
  a : Fin (finrank ℝ V) → ℝ
  b : Fin (finrank ℝ V) → ℝ
  z : Fin (finrank ℝ V) → ℝ
  hp : Shows base p a
  hq : Shows base q b
  hs : Shows base s z
  hu : Shows base u (fun r => -z r)
  hw : Shows base w (fun r => a r + b r)
  ht : Shows base t (fun r => a r + b r + z r)
  aa : ∑ r, a r * a r = 1
  bb : ∑ r, b r * b r = 1
  zz : ∑ r, z r * z r = 1
  ab : ∑ r, a r * b r = 0
  az : ∑ r, a r * z r = 0

variable [FiniteDimensional ℝ V]
variable {s u w t : Flag V}

theorem calculations (f : Frame V p q s u w t) :
    pair p p = 1 ∧ pair u u = 1 ∧ pair w w = 2 ∧
    pair p u = 0 ∧ pair p w = 1 ∧ pair q w = 1 := by
  rw [pairing f.hp f.hp, pairing f.hu f.hu, pairing f.hw f.hw, pairing f.hp f.hu,
    pairing f.hp f.hw, pairing f.hq f.hw]
  have e : ∑ r, f.b r * f.a r = 0 := by simp_rw [mul_comm (f.b _)]; exact f.ab
  simp only [neg_mul,mul_neg,neg_neg,mul_add,add_mul,Finset.sum_add_distrib,
    Finset.sum_neg_distrib, f.aa, f.bb, f.zz, f.ab, f.az, e]
  norm_num

/-- Data may use different bases even at the same line and spectator.
No transport, metric, QR data, or Euclidean inequalities are supplied. -/
structure Diagram (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] where
  P : Family V
  N : Family V
  W : Totals V
  T : Triples V
  mirror : ∀ i, Mirror (P (i+2)) (N i)
  frame : ∀ i r j, Frame V (P (fst i j)) (P (snd i j)) (P (outside i r)) (N i)
    (W i j) (T i r j)

variable [Nontrivial V]

theorem pairGap (d : Diagram V) : 3/140 < averageCost d.W := by
  let b := stdOrthonormalBasis ℝ V
  let σ := Equiv.addRight (2 : Fin 7)
  have o (i) : Opposite (d.P (σ i)) (d.N i) :=
    dual (d.mirror i) (d.frame i 0 0).hs (d.frame i 0 0).hu
  have h i j := calculations (d.frame i 0 j)
  letI : NeZero (finrank ℝ V) := ⟨(finrank_pos (R := ℝ) (M := V)).ne'⟩
  refine rawGap b d.P d.N d.W σ o (fun i => (h i 2).1) (fun i => (h i 0).2.1)
    (fun i j => (h i j).2.2.1) ?_ ?_
  · intro i
    exact ⟨(h i 2).2.2.2.1.ge,(h i 0).2.2.2.1.ge,(h i 1).2.2.2.1.ge⟩
  · intro i
    exact ⟨(h i 0).2.2.2.2.1.ge,(h i 0).2.2.2.2.2.ge,
      (h i 1).2.2.2.2.1.ge,(h i 1).2.2.2.2.2.ge,
      (h i 2).2.2.2.2.1.ge,(h i 2).2.2.2.2.2.ge⟩

#print axioms sameBin
#print axioms oppositeCuts
#print axioms split
#print axioms calculations
#print axioms pairGap
end
end Graviterra.SignedFrames
