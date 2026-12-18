import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Affine readings on the four faces of the integral tetrahedron of side three

This proves the missing-corner step in `docs/papers/zakharov-descent/tetrahedron3.md`.
We do not assume a disagreement graph, a cycle or any lower bound on populations.
There is a shorter argument using a sum of squares. At an absent corner, two of
the three pairwise differences have twice their value, up to sign, at the other
end of the corresponding edge. The remaining square is bounded by twice the sum
of those two squares. Summing gives `4 E ≤ 3 E`.

The target of the readings can be any rational vector space, in particular the
additive quotient of an extension field by the rational multiples of one.
-/

namespace Zakharov.Six.Gluing

open Finset

abbrev Vertex := Fin 4

variable {I W : Type*}

/-- The integral positions in the tetrahedron. Several labels can share one position. -/
def OnGrid (p : I → Vertex → ℕ) : Prop := ∀ l, ∑ v, p l v = 3

/-- Each coordinate on each incident face exceeds one somewhere. At a missing
corner this forces at least two of its three nearest edge positions to occur. -/
def Reaches (p : I → Vertex → ℕ) : Prop :=
  ∀ i v, i ≠ v → ∃ l, p l i = 0 ∧ 2 ≤ p l v

/-- The coefficients are the predicted corner values divided by three, so this
homogeneous formula includes arbitrary affine corrections. The diagonal entries
of `a` play no role. -/
def OnFaces [AddCommMonoid W] (p : I → Vertex → ℕ) (y : I → W)
    (a : Vertex → Vertex → W) : Prop :=
  ∀ l i, p l i = 0 → y l = ∑ v, p l v • a i v

/-- The three oriented differences add to zero. Two squared differences at the
other ends control the total around this vertex. -/
private theorem triangle (x y z X Y Z : ℚ) (h : x - y + z = 0)
    (h₁ : 4 * x^2 ≤ X^2 ∨ 4 * y^2 ≤ Y^2)
    (h₂ : 4 * x^2 ≤ X^2 ∨ 4 * z^2 ≤ Z^2)
    (h₃ : 4 * y^2 ≤ Y^2 ∨ 4 * z^2 ≤ Z^2) :
    4 * (x^2 + y^2 + z^2) ≤ 3 * (X^2 + Y^2 + Z^2) := by
  have hy : y = x + z := by linarith
  subst y
  rcases h₁ with hx | hy
  · rcases h₃ with hy | hz
    · linarith only [hx, hy, sq_nonneg (x + (x + z)), sq_nonneg Z]
    · linarith only [hx, hz, sq_nonneg (x - z), sq_nonneg Y]
  · rcases h₂ with hx | hz
    · linarith only [hx, hy, sq_nonneg (x + (x + z)), sq_nonneg Z]
    · linarith only [hy, hz, sq_nonneg (x + z + z), sq_nonneg X]

private def Frame (v i j k : Vertex) : Prop :=
  v ≠ i ∧ v ≠ j ∧ v ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (univ : Finset Vertex) = {v, i, j, k}

private instance (v i j k : Vertex) : Decidable (Frame v i j k) := by
  unfold Frame
  infer_instance

private theorem sum_frame {v i j k : Vertex} (hf : Frame v i j k)
    {M : Type*} [AddCommMonoid M] (f : Vertex → M) :
    ∑ u, f u = f v + (f i + (f j + f k)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hu⟩ := hf
  rw [hu, sum_insert, sum_insert, sum_insert, sum_singleton]
  all_goals simp [h₁, h₂, h₃, h₄, h₅, h₆]

private theorem step {p : I → Vertex → ℕ} {a : Vertex → Vertex → ℚ} {b : I → ℚ}
    (hp : OnGrid p) (hr : Reaches p) (ha : OnFaces p b a)
    {v i j k : Vertex} (hf : Frame v i j k) :
    4 * (a i v - a j v)^2 ≤ (a i k - a j k)^2 ∨
    4 * (a i v - a k v)^2 ≤ (a i j - a k j)^2 := by
  obtain ⟨l, hi, hv⟩ := hr i v (Ne.symm hf.1)
  have hs := hp l
  rw [sum_frame hf] at hs
  have hw (t : Vertex) (ht : p l t = 0) := ha l t ht
  have hle : p l v = 3 ∨ (p l v = 2 ∧ p l j = 0 ∧ p l k = 1) ∨
      (p l v = 2 ∧ p l j = 1 ∧ p l k = 0) := by omega
  rcases hle with h | ⟨h, hj, hk⟩ | ⟨h, hj, hk⟩
  · have hj : p l j = 0 := by omega
    have hk : p l k = 0 := by omega
    have h' := (hw i hi).symm.trans (hw j hj)
    rw [sum_frame hf, sum_frame hf] at h'
    simp [h, hi, hj, hk] at h'
    left
    have he : a i v = a j v := by linarith
    simpa [he] using sq_nonneg (a i k - a j k)
  · have h' := (hw i hi).symm.trans (hw j hj)
    rw [sum_frame hf, sum_frame hf] at h'
    simp [h, hi, hj, hk] at h'
    left
    have he : a i k - a j k = -2 * (a i v - a j v) := by linarith
    rw [he]
    linarith
  · have h' := (hw i hi).symm.trans (hw k hk)
    rw [sum_frame hf, sum_frame hf] at h'
    simp [h, hi, hj, hk] at h'
    right
    have he : a i j - a k j = -2 * (a i v - a k v) := by linarith
    rw [he]
    linarith

private def energy (x y z : ℚ) : ℚ := (x-y)^2 + (x-z)^2 + (y-z)^2

private theorem energy_nonneg (x y z : ℚ) : 0 ≤ energy x y z :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

private theorem energy_zero {x y z : ℚ} (h : energy x y z ≤ 0) : x = y ∧ x = z := by
  unfold energy at h
  constructor
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith only [h, sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith only [h, sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]))

private theorem corner_bound {p : I → Vertex → ℕ} {a : Vertex → Vertex → ℚ} {b : I → ℚ}
    (hp : OnGrid p) (hr : Reaches p) (ha : OnFaces p b a)
    {v i j k : Vertex} (hf : Frame v i j k) :
    4 * energy (a i v) (a j v) (a k v) ≤
      3 * ((a i k - a j k)^2 + (a i j - a k j)^2 + (a j i - a k i)^2) := by
  have hj : Frame v j i k := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hu⟩ := hf
    exact ⟨h₂, h₁, h₃, h₄.symm, h₆, h₅, by rw [hu, Finset.insert_comm i j]⟩
  have hk : Frame v k i j := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hu⟩ := hf
    exact ⟨h₃, h₁, h₂, h₅.symm, h₆.symm, h₄, by
      rw [hu, Finset.insert_comm k i, Finset.pair_comm k j]⟩
  refine triangle _ _ _ _ _ _ (by linarith) (step hp hr ha hf) ?_ ?_
  · simpa only [sub_sq_comm (a j v) (a i v), sub_sq_comm (a j k) (a i k)]
      using step hp hr ha hj
  · simpa only [sub_sq_comm (a k v) (a i v), sub_sq_comm (a k j) (a i j),
      sub_sq_comm (a k v) (a j v), sub_sq_comm (a k i) (a j i)] using step hp hr ha hk

/-- Select a face through each corner. -/
def incident (v : Vertex) : Vertex := if v = 0 then 1 else 0

private theorem agree_rat {p : I → Vertex → ℕ} {a : Vertex → Vertex → ℚ} {b : I → ℚ}
    (hp : OnGrid p) (hr : Reaches p) (ha : OnFaces p b a)
    (i v : Vertex) (h : i ≠ v) : a i v = a (incident v) v := by
  have h₀ := corner_bound hp hr ha (show Frame 0 1 2 3 by decide)
  have h₁ := corner_bound hp hr ha (show Frame 1 0 2 3 by decide)
  have h₂ := corner_bound hp hr ha (show Frame 2 0 1 3 by decide)
  have h₃ := corner_bound hp hr ha (show Frame 3 0 1 2 by decide)
  have total : energy (a 1 0) (a 2 0) (a 3 0) + energy (a 0 1) (a 2 1) (a 3 1) +
      energy (a 0 2) (a 1 2) (a 3 2) + energy (a 0 3) (a 1 3) (a 2 3) ≤ 0 := by
    unfold energy at *
    linarith only [h₀, h₁, h₂, h₃]
  have e₀ := energy_nonneg (a 1 0) (a 2 0) (a 3 0)
  have e₁ := energy_nonneg (a 0 1) (a 2 1) (a 3 1)
  have e₂ := energy_nonneg (a 0 2) (a 1 2) (a 3 2)
  have e₃ := energy_nonneg (a 0 3) (a 1 3) (a 2 3)
  obtain ⟨t₀, u₀⟩ := energy_zero (x := a 1 0) (y := a 2 0) (z := a 3 0)
    (by linarith only [total, e₁, e₂, e₃])
  obtain ⟨t₁, u₁⟩ := energy_zero (x := a 0 1) (y := a 2 1) (z := a 3 1)
    (by linarith only [total, e₀, e₂, e₃])
  obtain ⟨t₂, u₂⟩ := energy_zero (x := a 0 2) (y := a 1 2) (z := a 3 2)
    (by linarith only [total, e₀, e₁, e₃])
  obtain ⟨t₃, u₃⟩ := energy_zero (x := a 0 3) (y := a 1 3) (z := a 2 3)
    (by linarith only [total, e₀, e₁, e₂])
  fin_cases v <;> fin_cases i <;>
    simp [incident, ← t₀, ← t₁, ← t₂, ← t₃, ← u₀, ← u₁, ← u₂, ← u₃] at h ⊢

variable [AddCommGroup W] [Module ℚ W] {p : I → Vertex → ℕ}
  {y : I → W} {a : Vertex → Vertex → W}

/-- Every pair of face predictions agrees at its common corners, whether or not
those corners are occupied. Rational linear functionals separate the target. -/
theorem agree (hp : OnGrid p) (hr : Reaches p) (ha : OnFaces p y a)
    (i v : Vertex) (h : i ≠ v) : a i v = a (incident v) v := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  rw [map_sub, sub_eq_zero]
  refine agree_rat (a := fun t u => φ (a t u)) (b := fun l => φ (y l)) hp hr ?_ i v h
  intro l t ht
  simp only [ha l t ht, map_sum, map_nsmul]

/-- Every lattice point of the side-three tetrahedron belongs to a face. -/
theorem on_boundary (hp : OnGrid p) (l : I) : ∃ i, p l i = 0 := by
  have hs := hp l
  rw [Fin.sum_univ_four] at hs
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  omega

/-- Interpolate a single global affine reading. -/
theorem glue (hp : OnGrid p) (hr : Reaches p) (ha : OnFaces p y a) (l : I) :
    y l = ∑ v, p l v • a (incident v) v := by
  obtain ⟨i, hi⟩ := on_boundary hp l
  rw [ha l i hi]
  apply sum_congr rfl
  intro v _
  by_cases h : i = v
  · subst v
    simp only [hi, zero_smul]
  · rw [agree hp hr ha i v h]

/-- Local affine corrections modulo a rational linear subspace glue to one
global correction. No choice of representatives of quotient classes is needed. -/
theorem glue_mod (S : Submodule ℚ W) (hp : OnGrid p) (hr : Reaches p)
    (ha : ∀ l i, p l i = 0 → y l - ∑ v, p l v • a i v ∈ S) (l : I) :
    y l - ∑ v, p l v • a (incident v) v ∈ S := by
  have hq : OnFaces p (fun t => S.mkQ (y t)) (fun i v => S.mkQ (a i v)) := by
    intro t i hi
    have hk := ha t i hi
    rw [← S.ker_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero] at hk
    simpa only [map_sum, map_nsmul] using hk
  rw [← S.ker_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero, map_sum]
  simpa only [map_nsmul] using glue hp hr hq l

variable [Fintype I]

/-- The labels of a face, with the index of that face opposite its namesake vertex. -/
def labels (p : I → Vertex → ℕ) (i : Vertex) := univ.filter (fun l => p l i = 0)

/-- A projected positive-versus-signed comparison on the entire face, with
the consequence of spanning that no available coordinate is constant. -/
structure FaceComparison (p : I → Vertex → ℕ) (i : Vertex) where
  weight : I → ℚ
  signed : I → ℤ
  positive : ∀ l ∈ labels p i, 0 < weight l
  total : (∑ l ∈ labels p i, weight l) = 1
  signedTotal : (∑ l ∈ labels p i, signed l) = 1
  balance : ∀ v, ∑ l ∈ labels p i, weight l * (p l v : ℚ) =
    ((∑ l ∈ labels p i, signed l * (p l v : ℤ) : ℤ) : ℚ)
  varies : ∀ v, i ≠ v → ∃ s ∈ labels p i, ∃ t ∈ labels p i, p s v < p t v

/-- All four faces admit projected comparisons and vary in every incident coordinate. -/
def ActiveFaces (p : I → Vertex → ℕ) : Prop := ∀ i, Nonempty (FaceComparison p i)

namespace FaceComparison

variable {i : Vertex} (c : FaceComparison p i)

/-- Numerator of the common mean at a vertex. -/
def mean (v : Vertex) : ℤ := ∑ l ∈ labels p i, c.signed l * (p l v : ℤ)

/-- The common coordinate is strictly positive. -/
theorem positive_mean {v : Vertex} (hiv : i ≠ v) : 0 < c.mean v := by
  obtain ⟨s, _, t, ht, hlt⟩ := c.varies v hiv
  have hs : (0 : ℚ) < ∑ l ∈ labels p i, c.weight l * (p l v : ℚ) := by
    apply sum_pos'
    · intro l hl
      exact mul_nonneg (c.positive l hl).le (Nat.cast_nonneg _)
    · exact ⟨t, ht, mul_pos (c.positive t ht) (Nat.cast_pos.mpr (lt_of_le_of_lt
        (Nat.zero_le (p s v)) hlt))⟩
  rw [c.balance] at hs
  unfold mean
  exact_mod_cast hs

/-- Three strictly positive integral numerators summing to three force the
centroid. The exposed missing coordinate is zero. -/
theorem centroid (hp : OnGrid p) (v : Vertex) (hiv : i ≠ v) : c.mean v = 1 := by
  have sum_mean : (∑ j, c.mean j) = 3 := by
    unfold mean
    rw [sum_comm]
    calc
      _ = ∑ l ∈ labels p i, c.signed l * 3 := by
        apply sum_congr rfl
        intro l _
        rw [← mul_sum, ← Nat.cast_sum, hp l, Nat.cast_ofNat]
      _ = 3 := by rw [← sum_mul, c.signedTotal, one_mul]
  have hz : c.mean i = 0 := by
    apply sum_eq_zero
    intro l hl
    rw [(mem_filter.mp hl).2, Nat.cast_zero, mul_zero]
  have lb (j : Vertex) : (if i = j then 0 else 1 : ℤ) ≤ c.mean j := by
    split
    · subst j
      exact hz.ge
    · exact c.positive_mean (by assumption)
  have ha : (∑ j : Vertex, if i = j then 0 else 1 : ℤ) = 3 := by
    rw [Fin.sum_univ_four]
    fin_cases i <;> decide
  by_contra hn
  have hlt : (∑ j : Vertex, if i = j then 0 else 1 : ℤ) < ∑ j, c.mean j := by
    apply sum_lt_sum (fun j _ => lb j)
    refine ⟨v, mem_univ _, ?_⟩
    rw [if_neg hiv]
    have := c.positive_mean hiv
    omega
  omega

end FaceComparison

/-- If every incident coordinate were at most one, positivity would make it
identically one, contradicting the variation on the face. -/
theorem ActiveFaces.reaches (h : ActiveFaces p) (hp : OnGrid p) : Reaches p := by
  intro i v hiv
  obtain ⟨c⟩ := h i
  obtain ⟨t, ht, u, hu, htu⟩ := c.varies v hiv
  by_contra! he
  have hzero : p t v = 0 := by
    have := he u (mem_filter.mp hu).2
    omega
  have hs : (∑ l ∈ labels p i, c.weight l * (p l v : ℚ)) <
      ∑ l ∈ labels p i, c.weight l := by
    apply sum_lt_sum
    · intro l hl
      apply mul_le_of_le_one_right (c.positive l hl).le
      exact_mod_cast Nat.le_of_lt_succ (he l (mem_filter.mp hl).2)
    · exact ⟨t, ht, by simpa [hzero] using c.positive t ht⟩
  rw [c.total, c.balance] at hs
  change (c.mean v : ℚ) < 1 at hs
  rw [c.centroid hp v hiv, Int.cast_one] at hs
  exact lt_irrefl _ hs

/-- A facewise rational correction for a common height reading on all active
faces gives a global rational correction. Rational values are rational scalar
multiples of the chosen unit in the target. -/
theorem rational_correction (unit : W) (hp : OnGrid p) (hr : ActiveFaces p)
    (ha : ∀ i, ∃ c : Vertex → W, ∀ l, p l i = 0 →
      ∃ q : ℚ, y l - ∑ v, p l v • c v = q • unit) :
    ∃ c : Vertex → W, ∀ l, ∃ q : ℚ, y l - ∑ v, p l v • c v = q • unit := by
  choose b hb using ha
  refine ⟨fun v => b (incident v) v, fun l => ?_⟩
  have hs (t : I) (i : Vertex) (ht : p t i = 0) :
      y t - ∑ v, p t v • b i v ∈ Submodule.span ℚ {unit} := by
    obtain ⟨q, hq⟩ := hb i t ht
    exact Submodule.mem_span_singleton.mpr ⟨q, hq.symm⟩
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp
    (glue_mod (Submodule.span ℚ {unit}) hp (hr.reaches hp) hs l)
  exact ⟨q, hq.symm⟩

variable {K H : Type*} [Field K] [CharZero K] [Fintype H]

/-- Homogeneous tetrahedral coordinates and all remaining evaluation rows. -/
def rows (p : I → Vertex → ℕ) (Y : I → H → K) : Vertex ⊕ H → I → K :=
  Sum.elim (fun v l => (p l v : K)) (fun j l => Y l j)

/-- Every rational evaluation in the combined row space is already a rational
combination of the four projection rows. -/
def FullProjection (p : I → Vertex → ℕ) (Y : I → H → K) : Prop :=
  ∀ (g : H → K) (c : Vertex → K) (q : I → ℚ),
    (∀ l, (∑ j, g j * Y l j) - ∑ v, p l v • c v = (q l : K)) →
    ∃ r : Vertex → ℚ, ∀ l, q l = ∑ v, p l v • r v

/-- In a full projection with independent chosen rows, no nonzero common
height covector becomes rational by separate affine corrections on the four
active faces. The conclusion holds for any number of remaining heights. -/
theorem common_covector_zero {Y : I → H → K} (hp : OnGrid p) (ha : ActiveFaces p)
    (hfull : FullProjection p Y) (hind : LinearIndependent K (rows p Y)) (g : H → K)
    (hg : ∀ i, ∃ c : Vertex → K, ∀ l, p l i = 0 →
      ∃ q : ℚ, (∑ j, g j * Y l j) - ∑ v, p l v • c v = (q : K)) :
    g = 0 := by
  obtain ⟨c, hc⟩ := rational_correction (y := fun l => ∑ j, g j * Y l j) (1 : K)
    hp ha (by simpa [Algebra.smul_def] using hg)
  have hc' : ∀ l, ∃ q : ℚ, (∑ j, g j * Y l j) - ∑ v, p l v • c v = (q : K) := by
    simpa [Algebra.smul_def] using hc
  choose q hq using hc'
  obtain ⟨r, hr⟩ := hfull g c q hq
  let d : Vertex ⊕ H → K := Sum.elim (fun v => -(c v + (r v : K))) g
  have hz : ∑ m, d m • rows p Y m = 0 := by
    funext l
    rw [Fintype.sum_sum_type]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      d, rows, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, neg_mul, add_mul,
      Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have eq := hq l
    rw [hr] at eq
    simp only [Rat.cast_sum, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast] at eq
    simp_rw [mul_comm (c _) _, mul_comm (r _ : K) _]
    linear_combination eq
  funext j
  exact Fintype.linearIndependent_iff.mp hind d hz (.inr j)

end Zakharov.Six.Gluing
