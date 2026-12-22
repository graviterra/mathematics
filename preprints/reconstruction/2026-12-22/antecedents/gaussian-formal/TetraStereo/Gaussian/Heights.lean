import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heights of column systems

For convexity we work directly with the cut integral. An exchange at one
coordinate makes two shift vectors agree there, preserving their sum, all
previous agreements, and an upper bound for their total height. A bounded
midpoint-convex function on a segment satisfies the full convex inequality.
This avoids assumptions on interpolation, Gaussian scores, or path addition.
-/

noncomputable section
namespace Gaussian.Heights
open MeasureTheory

section Exchange
variable {ι : Type*} {f : (ι → ℝ) → ℝ}

/-- Translation of both arguments leaves the *difference* of heights invariant. -/
def TranslationInvariantDifference (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (x y : ι → ℝ) (c : ℝ), f (fun i => x i + c) - f (fun i => y i + c) = f x - f y

def Submodular (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y

private lemma exchange_ordered (hs : Submodular f) (ht : TranslationInvariantDifference f)
    (x y : ι → ℝ) (i : ι) (hi : y i ≤ x i) :
    ∃ u v : ι → ℝ, u i = v i ∧ (∀ j, x j = y j → u j = v j) ∧
      (∀ j, u j + v j = x j + y j) ∧ f u + f v ≤ f x + f y := by
  let c := (x i - y i) / 2
  let w := fun j => x j - c
  have hc : 0 ≤ c := by unfold c; linarith
  refine ⟨w ⊔ y, fun j => (w ⊓ y) j + c, ?_, ?_, ?_, ?_⟩
  · have h : y i ≤ w i := by unfold w c; linarith
    change max (w i) (y i) = min (w i) (y i) + c
    rw [max_eq_left h, min_eq_right h]
    unfold w c
    ring
  · intro j he
    have h : w j ≤ y j := by unfold w; linarith
    change max (w j) (y j) = min (w j) (y j) + c
    rw [max_eq_right h, min_eq_left h]
    unfold w
    linarith
  · intro j
    change max (w j) (y j) + (min (w j) (y j) + c) = _
    rw [← add_assoc, max_add_min]
    unfold w
    ring
  · have ht' := ht (w ⊓ y) w c
    have hw : (fun j => w j + c) = x := funext fun j => sub_add_cancel _ _
    rw [hw] at ht'
    linarith [hs w y]

/-- Each coordinate needs at most one exchange. No discretization of the shifts. -/
theorem exchanges (hs : Submodular f) (ht : TranslationInvariantDifference f)
    (x y : ι → ℝ) (s : Finset ι) :
    ∃ u v : ι → ℝ, (∀ j ∈ s, u j = v j) ∧ (∀ j, u j + v j = x j + y j) ∧
      f u + f v ≤ f x + f y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x, y, by simp, fun _ => rfl, le_rfl⟩
  | @insert i s _ ih =>
    obtain ⟨a, b, he, hsum, hf⟩ := ih
    rcases le_total (b i) (a i) with hi | hi
    · obtain ⟨u, v, hu, hv, h, h'⟩ := exchange_ordered hs ht a b i hi
      refine ⟨u, v, ?_, fun j => (h j).trans (hsum j), h'.trans hf⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hu
      · exact hv _ (he j hj)
    · obtain ⟨u, v, hu, hv, h, h'⟩ := exchange_ordered hs ht b a i hi
      refine ⟨u, v, ?_, fun j => by linarith [h j, hsum j], by linarith⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hu
      · exact hv _ (he j hj).symm

private theorem midpoint_bound [Fintype ι] (hs : Submodular f)
    (ht : TranslationInvariantDifference f) (x y : ι → ℝ) :
    2 * f (fun j => (x j + y j) / 2) ≤ f x + f y := by
  obtain ⟨u, v, he, h, h'⟩ := exchanges hs ht x y Finset.univ
  have huv : u = v := funext fun j => he j (Finset.mem_univ j)
  subst v
  have hu : (fun j => (x j + y j) / 2) = u := funext fun j => by linarith [h j]
  rw [hu]
  linarith

/-- A positive violation doubles on passing to one of the two half segments. -/
private theorem no_positive_defect (d : ℝ → ℝ)
    (hb : BddAbove (d '' Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Set.Icc (0 : ℝ) 1, 2 * d t ≤ d u)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : d t ≤ 0 := by
  let S := d '' Set.Icc 0 1
  have h : sSup S ≤ sSup S / 2 := by
    apply csSup_le (show S.Nonempty from ⟨d t, t, ht, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, hzu⟩ := hd z hz
    have : d u ≤ sSup S := le_csSup hb ⟨u, hu, rfl⟩
    linarith
  have : d t ≤ sSup S := le_csSup hb ⟨t, ht, rfl⟩
  linarith

theorem convex_of_exchange [Fintype ι] (hm : Monotone f) (hs : Submodular f)
    (htInvariant : TranslationInvariantDifference f) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let p := fun t : ℝ => fun i => (1 - t) * x i + t * y i
  let d := fun t : ℝ => f (p t) - ((1 - t) * f x + t * f y)
  have hbd : BddAbove (d '' Set.Icc 0 1) := by
    refine ⟨f (x ⊔ y) - min (f x) (f y), ?_⟩
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    apply sub_le_sub
    · apply hm
      intro i
      change (1 - t) * x i + t * y i ≤ max (x i) (y i)
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x i) (y i))
        (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left (le_max_right (x i) (y i)) ht]
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (f x) (f y)) (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left (min_le_right (f x) (f y)) ht]
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Set.Icc (0 : ℝ) 1, 2 * d t ≤ d u := by
    rintro t ⟨ht, ht'⟩
    rcases le_total (2 * t) 1 with h | h
    · refine ⟨2 * t, ⟨by linarith, h⟩, ?_⟩
      have m := midpoint_bound hs htInvariant x (p (2 * t))
      have hp : (fun i => (x i + p (2 * t) i) / 2) = p t := by
        funext i
        unfold p
        ring
      rw [hp] at m
      unfold d
      linarith
    · refine ⟨2 * t - 1, ⟨by linarith, by linarith⟩, ?_⟩
      have m := midpoint_bound hs htInvariant y (p (2 * t - 1))
      have hp : (fun i => (y i + p (2 * t - 1) i) / 2) = p t := by
        funext i
        unfold p
        ring
      rw [hp] at m
      unfold d
      linarith
  have h := no_positive_defect d hbd hd b ⟨hb, by linarith⟩
  unfold d p at h
  rw [show 1 - b = a by linarith] at h
  exact sub_nonpos.mp h

end Exchange

section RankIntegral
variable {ι L : Type*} [Fintype ι] [Lattice L] [OrderBot L]

/-- The maps `cut i` already include taking the image in column `i`.
Only modularity of the dimension and integrability after cancellation
are required from the ambient rank structure. -/
structure System (ι L : Type*) [Fintype ι] [Lattice L] [OrderBot L] where
  cut : ι → ℝ → L
  decreasing : ∀ i, Antitone (cut i)
  rank : L → ℝ
  mono : Monotone rank
  modular : ∀ A B, rank (A ⊔ B) + rank (A ⊓ B) = rank A + rank B
  rows : ℝ
  integrable : ∀ x : ι → ℝ, Integrable (fun b : ℝ =>
    rank (Finset.univ.sup fun i => cut i (b - x i)) - if b < 0 then rows else 0)

namespace System
variable (S : System ι L)

def spanAt (x : ι → ℝ) (b : ℝ) : L := Finset.univ.sup fun i => S.cut i (b - x i)
def density (x : ι → ℝ) (b : ℝ) : ℝ :=
  S.rank (S.spanAt x b) - if b < 0 then S.rows else 0
def height (x : ι → ℝ) : ℝ := ∫ b, S.density x b

theorem finite_density (x : ι → ℝ) : Integrable (S.density x) := S.integrable x

theorem span_mono {x y : ι → ℝ} (h : x ≤ y) (b : ℝ) : S.spanAt x b ≤ S.spanAt y b :=
  Finset.sup_mono_fun fun i _ => S.decreasing i (sub_le_sub_left (h i) b)

theorem monotone_height : Monotone S.height := by
  intro x y h
  apply integral_mono (S.finite_density x) (S.finite_density y)
  intro b
  exact sub_le_sub (S.mono (S.span_mono h b)) le_rfl

theorem submodular_height : Submodular S.height := by
  intro x y
  unfold height
  rw [← integral_add (S.finite_density _) (S.finite_density _),
    ← integral_add (S.finite_density x) (S.finite_density y)]
  apply integral_mono ((S.finite_density _).add (S.finite_density _))
    ((S.finite_density x).add (S.finite_density y))
  intro b
  have hj : S.spanAt (x ⊔ y) b ≤ S.spanAt x b ⊔ S.spanAt y b := by
    apply Finset.sup_le
    intro i hi
    change S.cut i (b - max (x i) (y i)) ≤ _
    rcases le_total (x i) (y i) with h | h
    · rw [max_eq_right h]
      exact le_sup_of_le_right (Finset.le_sup (f := fun j => S.cut j (b - y j)) hi)
    · rw [max_eq_left h]
      exact le_sup_of_le_left (Finset.le_sup (f := fun j => S.cut j (b - x j)) hi)
  have hm : S.spanAt (x ⊓ y) b ≤ S.spanAt x b ⊓ S.spanAt y b :=
    le_inf (S.span_mono inf_le_left b) (S.span_mono inf_le_right b)
  change S.density (x ⊔ y) b + S.density (x ⊓ y) b ≤ S.density x b + S.density y b
  unfold density
  linarith [S.mono hj, S.mono hm, S.modular (S.spanAt x b) (S.spanAt y b)]

theorem translation : TranslationInvariantDifference S.height := by
  intro x y c
  unfold height
  rw [← integral_sub (S.finite_density _) (S.finite_density _),
    ← integral_sub (S.finite_density x) (S.finite_density y)]
  have h : (fun b => S.density (fun i => x i + c) b - S.density (fun i => y i + c) b) =
      fun b => S.density x (b - c) - S.density y (b - c) := by
    funext b
    unfold density spanAt
    simp only [show ∀ b a : ℝ, b - (a + c) = b - c - a from fun _ _ => by ring,
      sub_sub_sub_cancel_right]
  rw [h]
  exact integral_sub_right_eq_self (fun b => S.density x b - S.density y b) c

/-- Theorem A, first conclusion. This holds even for ranks of non-Gaussian cuts. -/
theorem convex_height : ConvexOn ℝ Set.univ S.height :=
  convex_of_exchange S.monotone_height S.submodular_height S.translation

end System
end RankIntegral

#print axioms System.convex_height

/-!
## Pairing calculus

The following hypotheses isolate the two-flag interpolation step of the
manuscript. They do not assume a bilinear pairing or associative addition.
In particular the inequality for a third flag is one-sided.
-/

structure Geometry (F : Type*) where
  pair : F → F → ℝ
  join : F → F → F
  scale : ℝ → F → F
  symm : ∀ A B, pair A B = pair B A
  dist_nonneg : ∀ A B, 2 * pair A B ≤ pair A A + pair B B
  definite : ∀ A B, pair A A + pair B B ≤ 2 * pair A B → A = B
  norm_join : ∀ A B, pair (join A B) (join A B) = pair A A + pair B B + 2 * pair A B
  super : ∀ D A B, pair D A + pair D B ≤ pair D (join A B)
  homogeneous : ∀ D A (t : ℝ), 0 ≤ t → pair D (scale t A) = t * pair D A

namespace Geometry
variable {F : Type*} (G : Geometry F)

theorem super_left (D A B : F) : G.pair A D + G.pair B D ≤ G.pair (G.join A B) D := by
  rw [G.symm A D, G.symm B D, G.symm (G.join A B) D]
  exact G.super D A B

theorem pair_join_left (X Y : F) : G.pair X (G.join X Y) = G.pair X X + G.pair X Y := by
  have h := G.super (G.join X Y) X Y
  rw [G.norm_join, G.symm (G.join X Y) X, G.symm (G.join X Y) Y] at h
  linarith [G.super X X Y, G.super Y X Y, G.symm Y X]

theorem double (D A : F) : G.pair D (G.join A A) = 2 * G.pair D A := by
  have h : G.join A A = G.scale 2 A := by
    apply G.definite
    rw [G.norm_join, G.homogeneous _ _ _ zero_le_two, G.symm (G.scale 2 A) A,
      G.homogeneous _ _ _ zero_le_two, G.homogeneous _ _ _ zero_le_two, G.symm (G.join A A) A,
      G.pair_join_left]
    linarith
  rw [h, G.homogeneous _ _ _ zero_le_two]

theorem double_left (D A : F) : G.pair (G.join A A) D = 2 * G.pair A D := by
  rw [G.symm (G.join A A) D, G.double, G.symm D A]

theorem energy_nonneg (X : F) : 0 ≤ G.pair X X := by
  linarith [G.dist_nonneg X (G.join X X), G.norm_join X X, G.double X X]

/-- A continuity estimate from the nonnegative squared distance to `Y ⊞ tN`. -/
theorem pairing_bound (N Y X : F) (t : ℝ) (ht : 0 ≤ t) :
    2 * t * (G.pair N X - G.pair N Y) ≤
      G.pair X X + G.pair Y Y - 2 * G.pair X Y + t ^ 2 * G.pair N N := by
  have h := G.dist_nonneg X (G.join Y (G.scale t N))
  have k := G.super X Y (G.scale t N)
  rw [G.norm_join, G.homogeneous _ _ _ ht, G.symm (G.scale t N) N,
    G.homogeneous _ _ _ ht, G.homogeneous _ _ _ ht, G.symm Y N] at h
  rw [G.homogeneous _ _ _ ht, G.symm X N] at k
  linarith

/-- A two-copy diagram. `Y` is the shifted direct sum, `A` and `B` are
disjoint external copies, `C` is their arithmetic mean. The regroupings
are only required for the specified disjoint paths. -/
structure Copies (Y A B C : F) : Prop where
  same_energy : G.pair B B = G.pair A A
  orth_YA : G.pair Y A = 0
  orth_YB : G.pair Y B = 0
  orth_YC : G.pair Y C = 0
  orth_AB : G.pair A B = 0
  orth_sum : G.pair (G.join Y A) B = 0
  swap : G.join (G.join Y A) B = G.join (G.join Y B) A
  group : G.join (G.join Y A) B = G.join Y (G.join A B)
  mean : G.join C C = G.join A B

variable {G} {Y A B C : F}

namespace Copies
variable (c : G.Copies Y A B C)
include c

theorem half_energy : 2 * G.pair C C = G.pair A A := by
  have h := G.norm_join C C
  rw [c.mean, G.norm_join] at h
  linarith [c.same_energy, c.orth_AB]

/-- Testing the two disjoint regroupings against one another forces equality
of the mixed term, without a separate-concavity argument. -/
theorem mixed : G.pair (G.join Y A) (G.join Y B) = G.pair Y Y := by
  let P := G.join Y A
  let Q := G.join Y B
  have h := G.super (G.join P B) Q A
  have hs : G.join P B = G.join Q A := c.swap
  rw [← hs, G.norm_join] at h
  have hp := G.super_left Q P B
  have ha := G.super_left A P B
  have hq := G.super B Y B
  have hx := G.super_left Y Y A
  have hy := G.super_left B Y A
  unfold P Q at *
  apply le_antisymm
  · linarith [G.norm_join Y A, c.orth_sum, G.symm B Y, c.orth_YB, G.symm B A,
      c.orth_AB, G.super_left A Y A, c.orth_YA]
  · linarith [G.super (G.join Y A) Y B, G.symm A Y, c.orth_YA, c.orth_YB, c.orth_AB]

/-- A genuine midpoint identity on the copy diagram. -/
theorem midpoint :
    G.join (G.join Y A) (G.join Y B) = G.join (G.join Y C) (G.join Y C) := by
  let P := G.join Y A
  let Q := G.join Y B
  let R := G.join Y C
  let L := G.join P B
  have hL : L = G.join Q A := c.swap
  have hL' : L = G.join Y (G.join C C) := by rw [c.mean]; exact c.group
  have ep : G.pair P P = G.pair Y Y + G.pair A A := by
    unfold P
    rw [G.norm_join, c.orth_YA]
    ring
  have eq : G.pair Q Q = G.pair Y Y + G.pair A A := by
    unfold Q
    rw [G.norm_join, c.orth_YB, c.same_energy]
    ring
  have er : G.pair R R = G.pair Y Y + G.pair C C := by
    unfold R
    rw [G.norm_join, c.orth_YC]
    ring
  have el : G.pair L L = G.pair Y Y + 2 * G.pair A A := by
    unfold L
    rw [G.norm_join, ep, c.same_energy, show G.pair P B = 0 from c.orth_sum]
    ring
  have yl : G.pair Y L = G.pair Y Y := by
    rw [hL', G.pair_join_left, G.double, c.orth_YC]
    ring
  have ex : G.pair (G.join Y L) (G.join Y L) = 4 * G.pair Y Y + 2 * G.pair A A := by
    rw [G.norm_join, yl, el]
    ring
  have hpy : G.pair P Y ≥ G.pair Y Y := by
    unfold P
    linarith [G.super_left Y Y A, G.symm A Y, c.orth_YA]
  have hqy : G.pair Q Y ≥ G.pair Y Y := by
    unfold Q
    linarith [G.super_left Y Y B, G.symm B Y, c.orth_YB]
  have hpl : G.pair P L ≥ G.pair P P := by
    have : G.pair P B = 0 := c.orth_sum
    unfold L
    linarith [G.super P P B]
  have hql : G.pair Q L ≥ G.pair Q Q := by
    rw [hL]
    have : G.pair Q A ≥ 0 := by
      unfold Q
      linarith [G.super_left A Y B, c.orth_YA, G.symm B A, c.orth_AB]
    linarith [G.super Q Q A]
  have hpq : G.join P Q = G.join Y L := by
    apply G.definite
    rw [G.norm_join, ex, show G.pair P Q = G.pair Y Y from c.mixed]
    linarith [G.super_left (G.join Y L) P Q, G.super P Y L, G.super Q Y L]
  change G.join P Q = G.join R R
  rw [hpq]
  apply G.definite
  rw [G.norm_join R R, G.double, ex]
  have hcl : G.pair C L ≥ 2 * G.pair C C := by
    rw [hL']
    have h := G.super C Y (G.join C C)
    rw [G.double, G.symm C Y, c.orth_YC] at h
    linarith
  have hcr : G.pair L R ≥ G.pair Y Y + 2 * G.pair C C := by
    unfold R
    linarith [G.super L Y C, G.symm L Y, G.symm L C]
  have hyr : G.pair Y R ≥ G.pair Y Y := by
    unfold R
    linarith [G.super Y Y C, c.orth_YC]
  linarith [G.super_left R Y L, c.half_energy]

theorem midpoint_pairing (N : F) :
    G.pair N (G.join Y A) + G.pair N (G.join Y B) ≤ 2 * G.pair N (G.join Y C) := by
  have h := G.super N (G.join Y A) (G.join Y B)
  rw [c.midpoint, G.double] at h
  exact h

end Copies

/-- Fresh observations with centered kernel pairing, together with a fresh
copy operation. Only symmetry between two individual copies is required. -/
structure Context (G : Geometry F) (N Y : F) (fresh : F → Prop) : Prop where
  centered : ∀ A, fresh A → G.pair N A = 0
  copy : ∀ A, fresh A → ∃ B C, fresh C ∧ G.Copies Y A B C ∧
    G.pair N (G.join Y B) = G.pair N (G.join Y A)

namespace Context
variable {N : F} {fresh : F → Prop} (ctx : G.Context N Y fresh)
include ctx

/-- Repeated averaging leaves an arbitrarily small energy at least as
effective as the original context. The coefficients are `1 / 2^n`. -/
theorem dyadic_average (hA : fresh A) (n : ℕ) :
    ∃ X, fresh X ∧ (2 : ℝ) ^ n * G.pair X X = G.pair A A ∧
      G.pair N (G.join Y A) ≤ G.pair N (G.join Y X) := by
  induction n with
  | zero => exact ⟨A, hA, by simp, le_rfl⟩
  | succ n ih =>
    obtain ⟨X, hX, e, h⟩ := ih
    obtain ⟨B, C, hC, c, hs⟩ := ctx.copy X hX
    refine ⟨C, hC, ?_, ?_⟩
    · rw [pow_succ, mul_assoc, c.half_energy, e]
    · linarith [c.midpoint_pairing N]

/-- The limit step is proved quantitatively by testing against `Y ⊞ tN`.
No continuity or convergence property of the height is assumed. -/
theorem invariant (hA : fresh A) : G.pair N (G.join Y A) = G.pair N Y := by
  apply le_antisymm
  · let δ := G.pair N (G.join Y A) - G.pair N Y
    by_contra! h
    have hδ : 0 < δ := sub_pos.mpr h
    let t := δ / (G.pair N N + 1)
    have hp : 0 < G.pair N N + 1 := by linarith [G.energy_nonneg N]
    have ht : 0 < t := div_pos hδ hp
    have he : t * (G.pair N N + 1) = δ := div_mul_cancel₀ δ hp.ne'
    have htδ : 0 < t * δ := mul_pos ht hδ
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (G.pair A A / (t * δ)) (one_lt_two : (1 : ℝ) < 2)
    obtain ⟨X, _, ex, gx⟩ := ctx.dyadic_average hA n
    have hx : t * δ ≤ G.pair X X := by
      have bound := G.pairing_bound N Y (G.join Y X) t ht.le
      rw [G.norm_join, G.symm (G.join Y X) Y, G.pair_join_left] at bound
      have hg : δ ≤ G.pair N (G.join Y X) - G.pair N Y := sub_le_sub gx le_rfl
      linarith [mul_le_mul_of_nonneg_left hg ht.le, congrArg (fun z => t * z) he, sq_nonneg t]
    have hlt := (div_lt_iff₀ htδ).mp hn
    exact hlt.not_ge (ex ▸ mul_le_mul_of_nonneg_left hx (pow_nonneg zero_le_two n))
  · linarith [ctx.centered A hA, G.super N Y A]

end Context
end Geometry

#print axioms Geometry.Copies.midpoint
#print axioms Geometry.Context.invariant

/-!
## The kernel formula

Here a pairing with the kernel indicator is represented by its cut integral.
Centering is required only for the original, unshifted individual columns.
-/

def baseline (r a b : ℝ) : ℝ := if b < a then r else 0

private theorem baseline_step (r a c : ℝ) (h : a ≤ c) :
    Integrable (fun b => baseline r c b - baseline r a b) ∧
    (∫ b, baseline r c b - baseline r a b) = r * (c - a) := by
  have he : (fun b => baseline r c b - baseline r a b) =
      (Set.Ico a c).indicator (fun _ => r) := by
    funext b
    unfold baseline Set.indicator
    simp only [Set.mem_Ico]
    rcases lt_or_ge b a with hb | hb
    · simp [hb, hb.trans_le h, hb.not_ge]
    · simp [hb, hb.not_gt]
  rw [he]
  constructor
  · apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const (by simp [Real.volume_Ico])
  · rw [integral_indicator_const r measurableSet_Ico, Measure.real, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h), smul_eq_mul, mul_comm]

theorem integral_shift {g : ℝ → ℝ} {r : ℝ} (c : ℝ)
    (h : Integrable (fun b => g b - baseline r 0 b)) :
    Integrable (fun b => g (b - c) - baseline r 0 b) ∧
    (∫ b, g (b - c) - baseline r 0 b) = (∫ b, g b - baseline r 0 b) + r * c := by
  have hdiff : Integrable (fun b => baseline r c b - baseline r 0 b) ∧
      (∫ b, baseline r c b - baseline r 0 b) = r * c := by
    rcases le_total 0 c with hc | hc
    · simpa using baseline_step r 0 c hc
    · obtain ⟨hi, he⟩ := baseline_step r c 0 hc
      have hf : (fun b => baseline r c b - baseline r 0 b) =
          (fun b => -(baseline r 0 b - baseline r c b)) := by ext; ring
      rw [hf, integral_neg, he]
      exact ⟨hi.neg, by ring⟩
  have hf : (fun b => g (b - c) - baseline r 0 b) =
      fun b => (g (b - c) - baseline r 0 (b - c)) + (baseline r c b - baseline r 0 b) := by
    funext b
    simp only [baseline, sub_neg]
    ring
  rw [hf, integral_add (h.comp_sub_right c) hdiff.1, hdiff.2,
    integral_sub_right_eq_self (fun b => g b - baseline r 0 b) c]
  exact ⟨(h.comp_sub_right c).add hdiff.1, rfl⟩

section Kernel
variable {ι L F : Type*} [Fintype ι] [Lattice L] [OrderBot L]

namespace System

theorem common_shift (S : System ι L) (x : ι → ℝ) (c : ℝ) :
    S.height (fun i => x i + c) = S.height x + S.rows * c := by
  have h := (integral_shift (g := fun b => S.rank (S.spanAt x b)) (r := S.rows)
    c (S.finite_density x)).2
  unfold height density spanAt
  simp only [show ∀ b a : ℝ, b - (a + c) = b - c - a from fun _ _ => by ring]
  exact h

/-- A column rank presentation by kernel subtraction. `overlap` measures
the intersection of the shifted direct sum with the kernel at each level. -/
structure Kernel (S : System ι L) (x : ι → ℝ) (G : Geometry F) (N Y : F) where
  marginal : ι → ℝ → ℝ
  finite : ∀ i, Integrable (fun b => marginal i b - baseline 1 0 b)
  centered : ∀ i, (∫ b, marginal i b - baseline 1 0 b) = 0
  overlap : ℝ → ℝ
  subtraction : ∀ b, S.rank (S.spanAt x b) = (∑ i, marginal i (b - x i)) - overlap b
  pairing : G.pair N Y = ∫ b, overlap b - baseline (Fintype.card ι - S.rows) 0 b

variable {S S' : System ι L} {x : ι → ℝ} {G : Geometry F} {N Y A : F}

theorem kernel_formula (K : S.Kernel x G N Y) :
    S.height x = (∑ i, x i) - G.pair N Y := by
  let f := fun i b => K.marginal i (b - x i) - baseline 1 0 b
  have hf : ∀ i ∈ Finset.univ, Integrable (f i) := fun i _ =>
    (integral_shift (x i) (K.finite i)).1
  have hi : ∀ i, (∫ b, f i b) = x i := by
    intro i
    exact (integral_shift (x i) (K.finite i)).2.trans (by rw [K.centered]; ring)
  have he : (fun b => K.overlap b - baseline (Fintype.card ι - S.rows) 0 b) =
      fun b => (∑ i, f i b) - S.density x b := by
    funext b
    simp only [density, K.subtraction, f, baseline, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    split_ifs <;> ring
  rw [K.pairing, he, integral_sub (integrable_finset_sum _ hf) (S.finite_density x),
    integral_finset_sum _ hf]
  simp only [hi, height, sub_sub_cancel]

/-- Theorem A, second conclusion, given the two-flag pairing calculus,
kernel presentations, and fresh disjoint path diagrams. -/
theorem common_context {fresh : F → Prop} (ctx : G.Context N Y fresh)
    (hA : fresh A) (K : S.Kernel x G N Y) (K' : S'.Kernel x G N (G.join Y A)) :
    S'.height x = S.height x := by
  rw [kernel_formula K, kernel_formula K', ctx.invariant hA]

end System
end Kernel

#print axioms System.common_shift
#print axioms System.kernel_formula
#print axioms System.common_context

/-!
## Signed disjoint addition

The remaining lemmas take the elementary chain data of Section 2 as input.
There is no assumption of disjoint addition or disjoint orthogonality.
The bridge from partition quantiles to the finite diagrams is separate.
-/

namespace Geometry
variable {F : Type*} (G : Geometry F)

/-- Pairings obtained by comparing each elementary layer separately
with the synchronized product layer on its own chain. -/
structure ProductLayer (A B C : F) : Prop where
  left : G.pair A C = G.pair A A
  right : G.pair B C = G.pair B B
  energy : G.pair C C = G.pair A A + G.pair B B

namespace ProductLayer
variable {G} {A B C : F} (p : G.ProductLayer A B C)
include p

theorem distance_bound :
    G.pair C C + G.pair (G.join A B) (G.join A B) - 2 * G.pair C (G.join A B)
      ≤ 2 * G.pair A B := by
  linarith [G.super C A B, G.symm C A, G.symm C B, p.left, p.right, p.energy, G.norm_join A B]

theorem nonneg : 0 ≤ G.pair A B := by
  linarith [p.distance_bound, G.dist_nonneg C (G.join A B)]

theorem join_eq (h : G.pair A B = 0) : C = G.join A B := by
  apply G.definite
  linarith [p.distance_bound]

end ProductLayer

/-- Opposite signs have disjoint score intervals on a common chain.
For equal signs the unit layers have a product, even if the two actual
layers have unequal lengths. -/
def ElementaryPair (A B : F) : Prop :=
  G.pair A B = 0 ∨ ∃ X Y Z : F, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
    A = G.scale s X ∧ B = G.scale t Y ∧ G.ProductLayer X Y Z

/-- A signed chain expansion. The fold uses the given order and starts
from the zero flag. Its energy identity is tested on the same chain. -/
structure Chain {n : ℕ} (X : F) (a : Fin n → F) : Prop where
  expansion : X = (List.ofFn a).foldr G.join (G.scale 0 X)
  energy : (∑ i, G.pair X (a i)) = G.pair X X

/-- A synchronized subdivision at the jumps of two paths and at zero. -/
structure Layers (X Y L : F) where
  n : ℕ
  a : Fin n → F
  b : Fin n → F
  c : Fin n → F
  left : G.Chain X a
  right : G.Chain Y b
  product : G.Chain L c
  cross : ∀ i j, G.ElementaryPair (a i) (b j)
  synced : ∀ i, G.ProductLayer (a i) (b i) (c i)
  energy : G.pair L L = G.pair X X + G.pair Y Y

variable {G} {X Y L A B : F}

theorem ElementaryPair.nonneg (h : G.ElementaryPair A B) : 0 ≤ G.pair A B := by
  rcases h with h | ⟨X, Y, Z, s, t, hs, ht, rfl, rfl, hp⟩
  · exact h.ge
  · rw [G.homogeneous _ _ _ ht, G.symm (G.scale s X) Y, G.homogeneous _ _ _ hs, G.symm Y X]
    exact mul_nonneg ht (mul_nonneg hs hp.nonneg)

theorem Chain.super {n : ℕ} {a : Fin n → F} (h : G.Chain X a) (D : F) :
    (∑ i, G.pair D (a i)) ≤ G.pair D X := by
  have fold : ∀ l : List F, (l.map (G.pair D)).sum ≤
      G.pair D (l.foldr G.join (G.scale 0 X)) := by
    intro l
    induction l with
    | nil => simp [G.homogeneous _ _ 0 le_rfl]
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      exact (add_le_add le_rfl ih).trans (G.super D x _)
  have hp := fold (List.ofFn a)
  rw [← h.expansion, List.map_ofFn, List.sum_ofFn] at hp
  exact hp

namespace Layers
variable (p : G.Layers X Y L)
include p

theorem left_layer_nonneg (j : Fin p.n) : 0 ≤ G.pair X (p.b j) := by
  rw [G.symm]
  apply le_trans _ (p.left.super _)
  apply Finset.sum_nonneg
  intro i _
  rw [G.symm]
  exact (p.cross i j).nonneg

theorem right_layer_nonneg (i : Fin p.n) : 0 ≤ G.pair Y (p.a i) := by
  rw [G.symm]
  exact le_trans (Finset.sum_nonneg fun j _ => (p.cross i j).nonneg) (p.right.super _)

theorem nonneg : 0 ≤ G.pair X Y :=
  le_trans (Finset.sum_nonneg fun j _ => p.left_layer_nonneg j) (p.right.super _)

theorem layer_orthogonal (h : G.pair X Y = 0) (i j : Fin p.n) :
    G.pair (p.a i) (p.b j) = 0 := by
  have h1 : G.pair X (p.b j) ≤ 0 := by
    rw [← h]
    exact (Finset.single_le_sum (fun k _ => p.left_layer_nonneg k)
      (Finset.mem_univ j)).trans (p.right.super X)
  have h2 : G.pair (p.b j) (p.a i) ≤ G.pair (p.b j) X := by
    apply le_trans _ (p.left.super (p.b j))
    refine Finset.single_le_sum (f := fun k => G.pair (p.b j) (p.a k)) ?_ (Finset.mem_univ i)
    intro k _
    change 0 ≤ G.pair (p.b j) (p.a k)
    rw [G.symm]
    exact (p.cross k j).nonneg
  rw [G.symm (p.b j) X, G.symm (p.b j) (p.a i)] at h2
  exact le_antisymm (h2.trans h1) (p.cross i j).nonneg

/-- Orthogonality of the two paths forces each synchronized layer to
add exactly. The resulting sum is identified by zero squared distance. -/
theorem assemble (h : G.pair X Y = 0) : L = G.join X Y := by
  have hc : ∀ i, p.c i = G.join (p.a i) (p.b i) := fun i =>
    (p.synced i).join_eq (p.layer_orthogonal h i i)
  have hl : G.pair X X ≤ G.pair X L := by
    rw [← p.left.energy]
    refine le_trans (Finset.sum_le_sum ?_) (p.product.super X)
    intro i _
    rw [hc]
    linarith [G.super X (p.a i) (p.b i), p.left_layer_nonneg i]
  have hr : G.pair Y Y ≤ G.pair Y L := by
    rw [← p.right.energy]
    refine le_trans (Finset.sum_le_sum ?_) (p.product.super Y)
    intro i _
    rw [hc]
    linarith [G.super Y (p.a i) (p.b i), p.right_layer_nonneg i]
  apply G.definite
  linarith [G.norm_join X Y, G.super L X Y, p.energy, G.symm X L, G.symm Y L]

end Layers

/-- Two blocks of paths. For each pair the long signed extensions admit
opposites on their own chains. The last identity is the comparison of
the two extended chains, whose quantiles occupy successive intervals. -/
structure Blocks (G : Geometry F) (I J : Type*) where
  left : I → F
  right : J → F
  together : I → J → F
  layers : ∀ i j, G.Layers (left i) (right j) (together i j)
  extensions : ∀ i j, ∃ u u' : J, ∃ v v' : I,
    G.join (right u) (right u') = G.scale 0 (right u) ∧
    G.join (left v) (left v') = G.scale 0 (left v) ∧
    G.pair (together i u) (together v j) =
      G.pair (left i) (left v) + G.pair (right u) (right j)

namespace Blocks
variable {I J : Type*} (D : G.Blocks I J)

/-- The opposite extensions argument does not require a copy operation. -/
theorem disjoint_orthogonal (i : I) (j : J) : G.pair (D.left i) (D.right j) = 0 := by
  obtain ⟨u, u', v, v', hu, hv, h⟩ := D.extensions i j
  have hx : G.pair (D.left i) (D.right u) = 0 := by
    have h₁ := G.super (D.left i) (D.right u) (D.right u')
    rw [hu, G.homogeneous _ _ _ le_rfl] at h₁
    linarith [(D.layers i u).nonneg, (D.layers i u').nonneg]
  have hy : G.pair (D.left v) (D.right j) = 0 := by
    have h₁ := G.super_left (D.right j) (D.left v) (D.left v')
    rw [hv, G.symm (G.scale 0 (D.left v)) _, G.homogeneous _ _ _ le_rfl] at h₁
    linarith [(D.layers v j).nonneg, (D.layers v' j).nonneg]
  rw [(D.layers i u).assemble hx, (D.layers v j).assemble hy] at h
  apply le_antisymm _ (D.layers i j).nonneg
  linarith [G.super_left (G.join (D.left v) (D.right j)) (D.left i) (D.right u),
    G.super (D.left i) (D.left v) (D.right j), G.super (D.right u) (D.left v) (D.right j),
    (D.layers v u).nonneg, G.symm (D.right u) (D.left v)]

theorem disjoint_addition (i : I) (j : J) :
    D.together i j = G.join (D.left i) (D.right j) :=
  (D.layers i j).assemble (D.disjoint_orthogonal i j)

end Blocks
end Geometry

set_option format.width 200
#print axioms Geometry.Blocks.disjoint_orthogonal
#print axioms Geometry.Blocks.disjoint_addition

/-!
## Recovering ranks at atoms (Section 8)

The input here is the rank along one line of thresholds. Appending all
unit columns with zero paths fills the target at every level at or below
their shift. This yields the following exact left derivative at any shift.
-/
namespace Recovery
open Filter Topology

def filled (r : ℝ) (R : ℝ → ℝ) (s b : ℝ) : ℝ :=
  (if b ≤ s then r else R b) - baseline r 0 b

def height (r : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := ∫ b, filled r R s b

variable {r t s : ℝ} {R : ℝ → ℝ}

/-- Bounds for the exact finite difference, including discontinuous ranks. -/
theorem bounds (hm : Antitone R) (hf : ∀ u, Integrable (filled r R u)) (h : t < s) :
    r - R t ≤ slope (height r R) s t ∧ slope (height r R) s t ≤ r - R s := by
  let I := Set.Ioc t s
  have hi : ∀ a : ℝ, Integrable (I.indicator (fun _ => a)) := by
    intro a
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have he : ∀ a : ℝ, (∫ b, I.indicator (fun _ => a) b) = a * (s - t) := by
    intro a
    rw [integral_indicator_const a measurableSet_Ioc, Real.volume_real_Ioc_of_le h.le,
      smul_eq_mul, mul_comm]
  let d := fun b => filled r R s b - filled r R t b
  have hd : Integrable d := (hf s).sub (hf t)
  have hp (b : ℝ) : I.indicator (fun _ => r - R t) b ≤ d b ∧
      d b ≤ I.indicator (fun _ => r - R s) b := by
    unfold I Set.indicator d filled
    simp only [Set.mem_Ioc, sub_sub_sub_cancel_right]
    rcases le_or_gt b t with hbt | hbt
    · simp [hbt, hbt.trans h.le, hbt.not_gt]
    · rcases le_or_gt b s with hbs | hbs
      · simp only [hbt, hbs, hbt.not_ge, and_self, if_true, if_false]
        exact ⟨sub_le_sub le_rfl (hm hbt.le), sub_le_sub le_rfl (hm hbs)⟩
      · simp [hbs.not_ge, hbt.not_ge]
  have h₁ := integral_mono (hi (r - R t)) hd (fun b => (hp b).1)
  have h₂ := integral_mono hd (hi (r - R s)) (fun b => (hp b).2)
  have hd' : (∫ b, d b) = height r R s - height r R t := integral_sub (hf s) (hf t)
  rw [he, hd'] at h₁
  rw [he, hd'] at h₂
  rw [slope_comm, slope_def_field]
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mpr h₁, (div_le_iff₀ (sub_pos.mpr h)).mpr h₂⟩

theorem left_derivative (hm : Antitone R) (hf : ∀ u, Integrable (filled r R u))
    (hc : ContinuousWithinAt R (Set.Iio s) s) :
    HasDerivWithinAt (height r R) (r - R s) (Set.Iio s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Set.Iio s by simp)]
  have h : Tendsto (fun t => r - R t) (𝓝[<] s) (𝓝 (r - R s)) :=
    tendsto_const_nhds.sub hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (bounds hm hf (show t < s from ht)).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (bounds hm hf (show t < s from ht)).2

theorem recover (hm : Antitone R) (hf : ∀ u, Integrable (filled r R u))
    (hc : ContinuousWithinAt R (Set.Iio s) s) :
    R s = r - derivWithin (height r R) (Set.Iio s) s := by
  rw [(left_derivative hm hf hc).derivWithin (uniqueDiffWithinAt_Iio s)]
  ring

end Recovery

#print axioms Recovery.recover

/-!
## The fresh-cut estimate (Section 4.1)

On each finite compatible grid, the old cut has mass `d`, a fresh cut has
mass `p`, and each mixed rectangle has mass `c`. The laws for different
copy counts need not be coupled. Pairwise independence among fresh cuts
suffices. Independence of the old cut and a fresh cut is the conclusion.
-/
namespace FreshCut

structure Grid (n : ℕ) (d p c : ℝ) where
  atoms : ℕ
  w : Fin atoms → ℝ
  pos : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  X : Fin atoms → ℝ
  Y : Fin n → Fin atoms → ℝ
  indicator : ∀ a, X a ^ 2 = X a
  old : ∑ a, w a * X a = d
  fresh : ∀ i, ∑ a, w a * Y i a = p
  mixed : ∀ i, ∑ a, w a * X a * Y i a = c
  second : ∀ i j, ∑ a, w a * Y i a * Y j a = if i = j then p else p ^ 2

variable {n : ℕ} {d p c : ℝ}

theorem estimate (g : Grid n d p c) (hn : 0 < n) :
    (n : ℝ) * (c - d * p) ^ 2 ≤ d * (p * (1 - p)) := by
  let z := fun i a => g.Y i a - p
  let Z := fun a => ∑ i, z i a
  have pair (i j : Fin n) :
      (∑ a, g.w a * z i a * z j a) = if i = j then p * (1 - p) else 0 := by
    have exp (a : Fin g.atoms) : g.w a * z i a * z j a =
        g.w a * g.Y i a * g.Y j a - g.w a * g.Y i a * p -
          g.w a * g.Y j a * p + g.w a * p ^ 2 := by
      unfold z
      ring
    simp only [exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      g.total, g.fresh, g.second]
    split_ifs <;> ring
  have diag (i : Fin n) : (∑ a, g.w a * z i a * Z a) = p * (1 - p) := by
    simp only [Z, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [pair]
  have var : (∑ a, g.w a * Z a ^ 2) = n * (p * (1 - p)) := by
    have h (a : Fin g.atoms) : g.w a * Z a ^ 2 = ∑ i, g.w a * z i a * Z a := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      change _ = g.w a * Z a * Z a
      ring
    simp only [h]
    rw [Finset.sum_comm]
    simp [diag]
  have cross : (∑ a, g.w a * g.X a * Z a) = n * (c - d * p) := by
    have h (i : Fin n) : (∑ a, g.w a * g.X a * z i a) = c - d * p := by
      simp only [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, g.old, g.mixed]
    simp only [Z, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [h, mul_sub]
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (r := fun a => g.w a * g.X a * Z a) (f := fun a => g.w a * g.X a ^ 2)
    (g := fun a => g.w a * Z a ^ 2)
    (fun a _ => mul_nonneg (g.pos a) (sq_nonneg _))
    (fun a _ => mul_nonneg (g.pos a) (sq_nonneg _)) (fun _ _ => by ring)
  rw [var, cross] at cs
  simp only [g.indicator, g.old] at cs
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)
  linarith

/-- Arbitrarily many copies force factorization of the mixed rectangle. -/
theorem independent (copies : ∀ n > 0, Nonempty (Grid n d p c)) : c = d * p := by
  by_contra h
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  obtain ⟨n, hn⟩ := exists_nat_gt (d * (p * (1 - p)) / (c - d * p) ^ 2)
  obtain ⟨g⟩ := copies (n + 1) (Nat.succ_pos n)
  have hlt : d * (p * (1 - p)) / (c - d * p) ^ 2 < ((n + 1 : ℕ) : ℝ) :=
    lt_trans hn (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  exact (estimate g (Nat.succ_pos n)).not_gt ((div_lt_iff₀ hp).mp hlt)

end FreshCut

#print axioms FreshCut.independent
end Gaussian.Heights
