import TetraStereo.Combinatorics.FanoGap

/-! Computing the intersection-dimension pairing in an arbitrary common
basis. The basis need not be orthogonal. Within a comparison, adding the
same score on each position, including a score constant on each spectator
bin, cancels exactly. Scores are scaled as in SignedRank.Flag. -/
namespace Graviterra.Spectator

open Module SignedRank
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*}

structure Shows [DecidableEq ι] (b : Basis ι ℝ V) (p : Flag V) (x : ι → ℝ) where
  cut : Fin p.levels → Finset ι
  spans : ∀ i, p.U i = Submodule.span ℝ (b '' (cut i : Set ι))
  score : ∀ r, x r = p.offset + ∑ i, p.w i * (if r ∈ cut i then 1 else 0)

theorem columns (b : Basis ι ℝ V) (s : Finset ι) :
    finrank ℝ (Submodule.span ℝ (b '' (s : Set ι))) = s.card := by
  have h := finrank_span_eq_card (b.linearIndependent.comp
    (fun i : (↥s) => i.val) Subtype.val_injective)
  have e : Set.range (b ∘ fun i : (↥s) => i.val) = b '' (s : Set ι) := by ext z; simp
  rw [e,Fintype.card_coe] at h
  exact h

variable [DecidableEq ι]

theorem meet (b : Basis ι ℝ V) (s t : Finset ι) :
    Submodule.span ℝ (b '' (s : Set ι)) ⊓ Submodule.span ℝ (b '' (t : Set ι)) =
    Submodule.span ℝ (b '' ((s ∩ t : Finset ι) : Set ι)) := by
  ext m
  simp only [Submodule.mem_inf, Finset.coe_inter, Basis.mem_span_image, Set.subset_inter_iff]

def hit (s : Finset ι) (r : ι) : ℝ := if r ∈ s then 1 else 0

variable [Fintype ι]

theorem count (s : Finset ι) : ∑ r, hit s r = s.card := by
  unfold hit
  rw [Finset.sum_boole]
  congr 2
  ext r
  simp

theorem overlap (s t : Finset ι) : ∑ r, hit s r * hit t r = ((s ∩ t : Finset ι).card : ℝ) := by
  rw [← count]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : i ∈ s <;> simp [hit,h]

variable {b : Basis ι ℝ V} {p q : Flag V} {x y : ι → ℝ}

def rises (h : Shows b p x) (r : ι) := ∑ i, p.w i * hit (h.cut i) r

theorem total (h : Shows b p x) :
    ∑ r, rises h r = ∑ i, p.w i * (finrank ℝ (p.U i) : ℝ) := by
  unfold rises
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.mul_sum, count, h.spans i, columns]

theorem cross (h : Shows b p x) (k : Shows b q y) :
    ∑ r, rises h r * rises k r =
      ∑ i, ∑ j, p.w i * (q.w j * (finrank ℝ ↥(p.U i ⊓ q.U j) : ℝ)) := by
  unfold rises
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [h.spans i,k.spans j,meet,columns,← overlap, Finset.mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  ring


theorem pairing (h : Shows b p x) (k : Shows b q y) : pair p q = ∑ r, x r * y r := by
  have hf (r : ι) : x r = p.offset + rises h r := h.score r
  have hg (r : ι) : y r = q.offset + rises k r := k.score r
  have e (r : ι) : x r * y r = p.offset * q.offset + p.offset * rises k r +
      (q.offset * rises h r + rises h r * rises k r) := by
    rw [hf,hg]
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, total, cross, pair, TraceCut.joint, finrank_eq_card_basis b]
  ring

theorem distance (h : Shows b p x) (k : Shows b q y) :
    dist2 p q = ∑ r, (x r-y r)^2 := by
  rw [dist2,pairing h h,pairing k k,pairing h k,← Finset.sum_add_distrib,
      Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem cancel (h : Shows b p x) (k : Shows b q y) (s : ι → ℝ) {t u : Flag V}
    (ht : Shows b t (fun r => x r + s r)) (hu : Shows b u (fun r => y r + s r)) :
    dist2 t u = dist2 p q := by
  rw [distance ht hu,distance h k]
  simp only [add_sub_add_right_eq_sub]

#print axioms meet
#print axioms pairing
#print axioms distance
#print axioms cancel
end
end Graviterra.Spectator
