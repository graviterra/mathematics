import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact product ranks on additive exterior flags with signed weights

In one common adapted basis each exterior monomial has a Boolean mask.
For two lists of real coefficients, exact independence on uniform masks
holds precisely when no coordinate carries two nonzero coefficients.
The proof uses two corners of the joint distribution.
-/
namespace Graviterra.SignedExterior
noncomputable section

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

abbrev Mask (ι : Type) := ι → Bool

def term (a : ℝ) (s : Bool) := if s then a else -a
def score (f : ι → ℝ) (s : Mask ι) := ∑ i, term (f i) (s i)
def peak (f : ι → ℝ) := ∑ i, |f i|
def high (f : ι → ℝ) : Mask ι := fun i => decide (0 ≤ f i)
def low (f : ι → ℝ) : Mask ι := fun i => !(high f i)

def Independent (f g : ι → ℝ) : Prop :=
  ∀ x y : ℝ, Fintype.card {s : Mask ι // score f s = x ∧ score g s = y} *
    Fintype.card (Mask ι) =
    Fintype.card {s : Mask ι // score f s = x} * Fintype.card {s : Mask ι // score g s = y}

def Separated (f g : ι → ℝ) : Prop := ∀ i, f i = 0 ∨ g i = 0

theorem high_score (f : ι → ℝ) : score f (high f) = peak f := by
  apply sum_congr rfl
  intro i _
  by_cases h : 0 ≤ f i
  · simp [term,high,h,abs_of_nonneg h]
  · simp [term,high,h,abs_of_neg (lt_of_not_ge h)]

theorem low_score (f : ι → ℝ) : score f (low f) = -peak f := by
  rw [← high_score]
  unfold score
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  unfold low
  cases high f i <;> simp [term]

theorem coordinate_gap (f : ι → ℝ) (s : Mask ι) (i : ι) :
    |f i| - term (f i) (s i) ≤ peak f - score f s := by
  unfold peak score
  rw [← sum_sub_distrib]
  apply single_le_sum _ (mem_univ i)
  intro j _
  cases s j
  · exact sub_nonneg.mpr (neg_le_abs (f j))
  · exact sub_nonneg.mpr (le_abs_self (f j))

theorem flip_score (f : ι → ℝ) (s : Mask ι) :
    score f (fun i => !(s i)) = -score f s := by
  unfold score
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  cases h : s i <;> simp [term,h]

theorem two_corners {f g : ι → ℝ} (h : Independent f g) :
    ∃ s t : Mask ι, score f s = peak f ∧ score g s = peak g ∧
      score f t = peak f ∧ score g t = -peak g := by
  have lift (y : ℝ) (hy : ∃ s, score g s = y) :
      ∃ s, score f s = peak f ∧ score g s = y := by
    obtain ⟨u,hu⟩ := hy
    have h₁ : 0 < Fintype.card {s : Mask ι // score f s = peak f} :=
      Fintype.card_pos_iff.mpr ⟨⟨high f,high_score f⟩⟩
    have h₂ : 0 < Fintype.card {s : Mask ι // score g s = y} :=
      Fintype.card_pos_iff.mpr ⟨⟨u,hu⟩⟩
    have hh := Nat.mul_pos h₁ h₂
    rw [← h (peak f) y] at hh
    obtain ⟨⟨v,hv⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right hh)
    exact ⟨v,hv⟩
  obtain ⟨s,hs,hs'⟩ := lift (peak g) ⟨high g, high_score g⟩
  obtain ⟨t,ht,ht'⟩ := lift (-peak g) ⟨low g, low_score g⟩
  exact ⟨s,t,hs,hs',ht,ht'⟩

/-- Even approximate corners bound coordinate overlap. Each loss on
the right is nonnegative. -/
theorem overlap_bound (f g : ι → ℝ) (s t : Mask ι) (i : ι) :
    2 * min |f i| |g i| ≤
      (peak f - score f s) + (peak g - score g s) +
        (peak f - score f t) + (peak g + score g t) := by
  have h₁ := coordinate_gap f s i
  have h₂ := coordinate_gap g s i
  have h₃ := coordinate_gap f t i
  have h₄ := coordinate_gap g (fun j => !(t j)) i
  rw [flip_score] at h₄
  have h₅ := min_le_left |f i| |g i|
  have h₆ := min_le_right |f i| |g i|
  cases hs : s i <;> cases ht : t i <;>
    simp only [hs,ht,term,Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false]
      at h₁ h₂ h₃ h₄ <;>
    linarith [le_abs_self (f i), neg_le_abs (f i), le_abs_self (g i), neg_le_abs (g i)]

theorem separated {f g : ι → ℝ} (h : Independent f g) : Separated f g := by
  obtain ⟨s,t,hs,hs',ht,ht'⟩ := two_corners h
  intro i
  have hi := overlap_bound f g s t i
  rw [hs,hs',ht,ht'] at hi
  by_contra! hc
  have : 0 < min |f i| |g i| := lt_min (abs_pos.mpr hc.1) (abs_pos.mpr hc.2)
  linarith

#print axioms separated

private def mix (f : ι → ℝ) (s t : Mask ι) : Mask ι :=
  fun i => if f i = 0 then t i else s i

private theorem mix_left (f : ι → ℝ) (s t : Mask ι) : score f (mix f s t) = score f s := by
  apply sum_congr rfl
  intro i _
  by_cases h : f i = 0 <;> simp [mix,h,term]

private theorem mix_right {f g : ι → ℝ} (h : Separated f g) (s t : Mask ι) :
    score g (mix f s t) = score g t := by
  apply sum_congr rfl
  intro i _
  rcases h i with hi | hi <;> simp [mix,hi,term]

omit [Fintype ι] in
private theorem mix_twice (f : ι → ℝ) (s t : Mask ι) :
    mix f (mix f s t) (mix f t s) = s := by
  ext i
  by_cases h : f i = 0 <;> simp [mix,h]

theorem independent_iff {f g : ι → ℝ} : Independent f g ↔ Separated f g := by
  refine ⟨separated, ?_⟩
  intro h x y
  rw [← Fintype.card_prod, ← Fintype.card_prod]
  apply Fintype.card_congr
  exact
    { toFun := fun ⟨⟨s,hx,hy⟩,t⟩ =>
        (⟨mix f s t,(mix_left f s t).trans hx⟩,⟨mix f t s,(mix_right h t s).trans hy⟩)
      invFun := fun ⟨⟨s,hx⟩,⟨t,hy⟩⟩ =>
        (⟨mix f s t,(mix_left f s t).trans hx,(mix_right h s t).trans hy⟩,mix f t s)
      left_inv := by rintro ⟨⟨s,hx,hy⟩,t⟩; simp [mix_twice]
      right_inv := by rintro ⟨⟨s,hx⟩,⟨t,hy⟩⟩; simp [mix_twice] }

private theorem overlap_identity (a b : ℝ) :
    |a+b| + |a-b| + 2 * min |a| |b| = 2 * |a| + 2 * |b| := by
  simp only [abs_eq_max_neg,max_def,min_def]
  split_ifs <;> linarith

/-- Exact amount by which the two signed corner maxima fall short. -/
theorem peak_deficit (f g : ι → ℝ) :
    peak (f+g) + peak (f-g) + 2 * (∑ i, min |f i| |g i|) =
      2 * peak f + 2 * peak g := by
  unfold peak
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => overlap_identity (f i) (g i)

#print axioms independent_iff
#print axioms peak_deficit

/-- Removing all negative grades commutes with a sum of independent lifts. -/
theorem positive_sum {f g : ι → ℝ} (h : Independent f g) (i : ι) :
    max (f i + g i) 0 = max (f i) 0 + max (g i) 0 := by
  rcases separated h i with hi | hi <;> simp [hi]

theorem negative_sum {f g : ι → ℝ} (h : Independent f g) (i : ι) :
    max (-(f i + g i)) 0 = max (-f i) 0 + max (-g i) 0 := by
  rcases separated h i with hi | hi <;> simp [hi]

theorem energy_split (a : ℝ) :
    (max a 0)^2 + (max (-a) 0)^2 = a^2 := by
  simp only [max_def]
  split_ifs <;> nlinarith

theorem signed_contraction (a b : ℝ) :
    (max a 0 - max b 0)^2 + (max (-a) 0 - max (-b) 0)^2 ≤ (a-b)^2 := by
  have ha := energy_split a
  have hb := energy_split b
  have hx : 0 ≤ max a 0 * max (-b) 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hy : 0 ≤ max (-a) 0 * max b 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have he : max a 0 - max (-a) 0 = a := by simp only [max_def]; split_ifs <;> linarith
  have hf : max b 0 - max (-b) 0 = b := by simp only [max_def]; split_ifs <;> linarith
  have hm := congrArg₂ (· * ·) he hf
  nlinarith

def normSq (x : ι → ℝ) : ℝ := ∑ i, (x i)^2
def distSq (a b : ι → ℝ) : ℝ := ∑ i, (a i - b i)^2
def pos (a : ι → ℝ) (i : ι) := max (a i) 0
def neg (a : ι → ℝ) (i : ι) := max (-a i) 0

theorem norm_split (x : ι → ℝ) : normSq (pos x) + normSq (neg x) = normSq x := by
  unfold normSq
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => energy_split _

theorem dist_contraction (a b : ι → ℝ) :
    distSq (pos a) (pos b) + distSq (neg a) (neg b) ≤ distSq a b := by
  unfold distSq
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => signed_contraction _ _

/-- Transfer a homogeneous lower bound on each of the two nonnegative
parts to the signed comparisons. The lists concatenate all the singleton
grades and all the comparison grades, respectively. -/
theorem signed_transfer {κ : Type} [Fintype κ] (x : ι → ℝ) (a b : κ → ℝ)
    (c : ℝ)
    (hp : c * normSq (pos x) ≤ distSq (pos a) (pos b))
    (hn : c * normSq (neg x) ≤ distSq (neg a) (neg b)) :
    c * normSq x ≤ distSq a b := by
  rw [← norm_split x,mul_add]
  exact (add_le_add hp hn).trans (dist_contraction a b)

/-- Conditional on the two unsigned bounds, the 21 signed comparisons
of normalized point grades have total squared distance at least 21/16.
The last two hypotheses are the comparison-to-total estimate and the
incident midpoint estimate. -/
theorem signed_bounds {κ : Type} [Fintype κ] (x : ι → ℝ) (a b : κ → ℝ)
    (D C : ℝ)
    (hx : normSq x = 7)
    (hp : 3/16 * normSq (pos x) ≤ distSq (pos a) (pos b))
    (hn : 3/16 * normSq (neg x) ≤ distSq (neg a) (neg b))
    (hD : distSq a b ≤ 21 * D)
    (hC : distSq a b ≤ 336 * (1-C)) :
    21/16 ≤ distSq a b ∧ 1/16 ≤ D ∧ C ≤ 255/256 := by
  have h := signed_transfer x a b (3/16) hp hn
  rw [hx] at h
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms positive_sum
#print axioms negative_sum
#print axioms signed_transfer
#print axioms signed_bounds

end
end Graviterra.SignedExterior
