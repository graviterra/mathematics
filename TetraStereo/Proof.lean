module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

public section

open Polynomial

/-!
The substitution argument adapts the Graviterra proofs in
ShearDyadicOrbit and ProbeSlopes to every integer exponent above one.
-/

noncomputable section
namespace Graviterra.Probe

open scoped nonZeroDivisors

variable {K L : Type*} [Field K] [Field L] [Algebra K[X] L] [IsFractionRing K[X] L]

local notation "ι" => (algebraMap K[X] L)

/-- Subtract a scalar to handle the case of equal degrees without
choosing a relatively prime numerator and denominator. -/
theorem shifted (z : L) (h : ∀ a : K, z ≠ ι (C a)) :
    ∃ (a : K) (p q : K[X]), p ≠ 0 ∧ q ≠ 0 ∧ p.natDegree ≠ q.natDegree ∧
      (z - ι (C a)) * ι q = ι p := by
  obtain ⟨⟨p,d⟩,eq⟩ := IsLocalization.surj K[X]⁰ z
  let q := d.val
  change z * ι q = ι p at eq
  have hq : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have ni : ι q ≠ 0 := fun he =>
    hq (IsFractionRing.injective K[X] L (he.trans (map_zero _).symm))
  have nonzero (a : K) : p - C a * q ≠ 0 := by
    intro ht
    apply h a
    apply mul_right_cancel₀ ni
    rw [eq, sub_eq_zero.mp ht, map_mul]
  by_cases same : p.natDegree = q.natDegree
  · let a := p.leadingCoeff / q.leadingCoeff
    refine ⟨a, p - C a * q, q, nonzero a, hq, ?_, ?_⟩
    · intro hh
      apply leadingCoeff_ne_zero.mpr (nonzero a)
      rw [← coeff_natDegree, hh, coeff_sub, coeff_C_mul, coeff_natDegree,
        ← same, coeff_natDegree, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq), sub_self]
    rw [sub_mul, eq, map_sub, map_mul]
  exact ⟨0, p, q, by simpa using nonzero 0, hq, same, by simpa using eq⟩

theorem fixed_iff {e : ℕ} (he : 1 < e) (σ : L →+* L)
    (hs : ∀ p : K[X], σ (ι p) = ι (expand K e p)) (z : L) :
    σ z = z ↔ ∃ a : K, z = ι (C a) := by
  constructor
  · intro hz
    by_contra! h
    obtain ⟨a, p, q, hp, hq, hd, eq⟩ := shifted (K := K) z h
    have hu : (z - ι (C a)) * ι (expand K e q) = ι (expand K e p) := by
      simpa only [map_mul, map_sub, hs, hz, expand_C] using congrArg σ eq
    have cross : expand K e p * q = p * expand K e q := by
      apply IsFractionRing.injective K[X] L
      rw [map_mul, map_mul, ← hu, ← eq]
      exact mul_right_comm _ _ _
    have hp' : 0 < e := lt_trans Nat.zero_lt_one he
    have deg := congrArg natDegree cross
    rw [natDegree_mul ((expand_ne_zero hp').mpr hp) hq,
      natDegree_mul hp ((expand_ne_zero hp').mpr hq), natDegree_expand, natDegree_expand] at deg
    have dc : (p.natDegree : ℤ) * e + q.natDegree =
        p.natDegree + (q.natDegree : ℤ) * e := by exact_mod_cast deg
    have prod : ((p.natDegree : ℤ) - q.natDegree) * ((e : ℤ) - 1) = 0 := by
      linarith only [dc]
    have ne : (e : ℤ) ≠ 1 := by exact_mod_cast he.ne'
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr ne))
    exact hd (by exact_mod_cast hh)
  · rintro ⟨a, rfl⟩
    rw [hs, expand_C]

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module L V] [Module L W]

theorem intertwines {e : ℕ} (σ : L →+* L)
    (hs : ∀ p : K[X], σ (ι p) = ι (expand K e p))
    (T : V ≃+ W) (hc : ∀ (c : K) (x : V), T (ι (C c) • x) = ι (C c) • T x)
    (hx : ∀ x : V, T (ι X • x) = ι X ^ e • T x) (a : L) (x : V) :
    T (a • x) = σ a • T x := by
  have poly (p : K[X]) : ∀ v : V, T (ι p • v) = σ (ι p) • T v := by
    induction p using Polynomial.induction_on with
    | C c =>
      intro v
      rw [hs, expand_C, hc]
    | add p q hp hq =>
      intro v
      rw [map_add ι, add_smul, map_add T, hp, hq, map_add σ, add_smul]
    | monomial k c ih =>
      intro v
      rw [pow_succ, ← mul_assoc, map_mul ι _ X, mul_smul, ih, hx, map_mul σ,
        hs X, expand_X, map_pow, mul_smul]
  obtain ⟨p, q, hq, eq⟩ := IsFractionRing.div_surjective K[X] a
  have den : ι q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  calc
    T (a • x) = T ((a * ι q) • ((ι q)⁻¹ • x)) := by rw [mul_smul, smul_inv_smul₀ den]
    _ = σ (a * ι q) • T ((ι q)⁻¹ • x) := by
      rw [← eq, div_mul_cancel₀ _ den]
      exact poly p _
    _ = σ a • T x := by rw [map_mul, mul_smul, ← poly q, smul_inv_smul₀ den]

end Graviterra.Probe
end

noncomputable section
namespace Graviterra.Probe
variable {L V W : Type*} [Field L] [AddCommGroup V] [AddCommGroup W]
  [Module L W] (T : V ≃+ W)

def line (a : L) : Set (V × W) := {z | z.2 = a • T z.1}

theorem moved [Module L V] (σ : L →+* L) (ht : ∀ a : L, ∀ x : V, T (a • x) = σ a • T x)
    {a : L} (ha : a ≠ 0) :
    (fun z : V × W => (a • z.1, a • z.2)) '' {z | z.2 = T z.1} =
      line T (a / σ a) := by
  have na : σ a ≠ 0 := (IsUnit.map σ ha.isUnit).ne_zero
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x.2 = T x.1 at hx
    change a • x.2 = (a / σ a) • T (a • x.1)
    rw [hx, ht, ← mul_smul, div_mul_cancel₀ _ na]
  · intro hz
    change z.2 = (a / σ a) • T z.1 at hz
    refine ⟨(a⁻¹ • z.1, T (a⁻¹ • z.1)), rfl, Prod.ext ?_ ?_⟩
    · exact smul_inv_smul₀ ha _
    · change a • T (a⁻¹ • z.1) = z.2
      rw [ht, map_inv₀, ← mul_smul, ← div_eq_mul_inv]
      exact hz.symm

theorem complementary {a b : L} (ne : a ≠ b) :
    line T a ∩ line T b = {0} ∧
      ∀ z : V × W, ∃ u ∈ line T a, ∃ v ∈ line T b, u + v = z := by
  have hab : a - b ≠ 0 := sub_ne_zero.mpr ne
  constructor
  · ext z
    change (z.2 = a • T z.1 ∧ z.2 = b • T z.1) ↔ z = 0
    constructor
    · rintro ⟨h₁, h₂⟩
      have cancel : (a - b) • T z.1 = 0 := by rw [sub_smul, ← h₁, ← h₂, sub_self]
      have kill : T z.1 = 0 := by
        rw [← inv_smul_smul₀ hab (T z.1), cancel, smul_zero]
      refine Prod.ext (T.injective (kill.trans (map_zero T).symm)) ?_
      change z.2 = 0
      rw [h₁, kill, smul_zero]
    · rintro rfl
      simp
  · rintro ⟨x, y⟩
    let d := (a - b)⁻¹ • (y - b • T x)
    obtain ⟨v, hv⟩ := T.surjective d
    have diff : a • d - b • d = y - b • T x := by
      rw [← sub_smul]
      exact smul_inv_smul₀ hab _
    refine ⟨(v, a • T v), rfl, (x - v, b • T (x - v)), rfl, Prod.ext ?_ ?_⟩
    · change v + (x - v) = x
      abel
    · change a • T v + b • T (x - v) = y
      rw [map_sub, smul_sub, hv]
      calc
        _ = (a • d - b • d) + b • T x := by abel
        _ = y := by rw [diff, sub_add_cancel]

theorem line_eq_iff [Nontrivial V] (a b : L) : line T a = line T b ↔ a = b := by
  refine ⟨fun same => ?_, fun h => by rw [h]⟩
  by_contra ne
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have mem : (v, a • T v) ∈ line T a ∩ line T b := by
    rw [← same]
    exact ⟨rfl, rfl⟩
  rw [(complementary T ne).1] at mem
  exact hv (congrArg Prod.fst (Set.mem_singleton_iff.mp mem))

theorem slope_iff (σ : L →+* L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    a / σ a = b / σ b ↔ σ (a / b) = a / b := by
  have na : σ a ≠ 0 := (IsUnit.map σ ha.isUnit).ne_zero
  have nb : σ b ≠ 0 := (IsUnit.map σ hb.isUnit).ne_zero
  rw [div_eq_div_iff na nb, map_div₀, div_eq_div_iff nb hb, mul_comm (σ a), eq_comm]

end Graviterra.Probe
end

/-!
# Graviterra · Graph code for a power substitution

Theorem 1 of *One subspace detects a hidden rational function*.
The field L is a field of fractions of K[X]. Its indeterminate acts
on two nonzero vector spaces V and W. The additive isomorphism T
respects constants and intertwines X with X raised to e.

Observe the image of the graph of T under simultaneous multiplication
by a nonzero rational function. Two images agree exactly when the
quotient is constant. Otherwise their intersection is zero and their
sum is the entire product.
-/

namespace Graviterra.Probe

theorem graph_code
    (K L : Type*) [Field K] [Field L] [Algebra K[X] L] [IsFractionRing K[X] L]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module L V] [Module L W] [Nontrivial V]
    (T : V ≃+ W) (e : ℕ) (he : 1 < e)
    (constant : ∀ (c : K) (x : V),
      T (algebraMap K[X] L (C c) • x) = algebraMap K[X] L (C c) • T x)
    (power : ∀ x : V,
      T (algebraMap K[X] L X • x) = (algebraMap K[X] L X) ^ e • T x)
    (a b : L) (ha : a ≠ 0) (hb : b ≠ 0) :
    let S := {z : V × W | z.2 = T z.1}
    let image (c : L) := (fun z : V × W => (c • z.1, c • z.2)) '' S
    (image a = image b ↔ ∃ r : K, a / b = algebraMap K[X] L (C r)) ∧
      (image a ≠ image b →
        image a ∩ image b = {0} ∧
        ∀ z : V × W, ∃ u ∈ image a, ∃ v ∈ image b, u + v = z) := by
  let σ : L →+* L := IsFractionRing.lift
    (g := (algebraMap K[X] L).comp (expand K e).toRingHom)
    ((IsFractionRing.injective K[X] L).comp (expand_injective (lt_trans Nat.zero_lt_one he)))
  have hs (p : K[X]) : σ (algebraMap K[X] L p) = algebraMap K[X] L (expand K e p) := by
    unfold σ
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have ht := intertwines σ hs T constant power
  dsimp only
  rw [moved T σ ht ha, moved T σ ht hb]
  constructor
  · rw [line_eq_iff, slope_iff σ ha hb]
    exact fixed_iff he σ hs _
  · intro ne
    exact complementary T fun h => ne ((line_eq_iff T _ _).2 h)

end Graviterra.Probe
