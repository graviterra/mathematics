module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

public section

noncomputable section
namespace Graviterra.ScalarPencil

variable {K X Y : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

variable (A J : X →ₗ[K] Y)

def pencil (a : K) : X →ₗ[K] Y := A - a • J

def part (V : Submodule K X) (a : K) : Submodule K X :=
  V ⊓ LinearMap.ker (pencil A J a)

def block (V : Submodule K X) (s : Finset K) : Submodule K X :=
  s.sup (part A J V)

/-- The assumptions are just monotonicity, closure and rank-nullity. -/
structure Data where
  good : Submodule K X → Prop
  r : Submodule K X → ℝ
  u : Submodule K Y → ℝ
  mono_r : Monotone r
  mono_u : Monotone u
  zero : u ⊥ = 0
  bot : good ⊥
  top : good ⊤
  sup : ∀ {S T}, good S → good T → good (S ⊔ T)
  ker : ∀ {S}, good S → ∀ a, good (part A J S a)
  nullity : ∀ {S}, good S → ∀ a,
    r S = r (part A J S a) + u (S.map (pencil A J a))

variable {A J} (D : Data A J)

lemma part_apply {a b : K} {V : Submodule K X} {x : X} (hx : x ∈ part A J V a) :
    pencil A J b x = (a - b) • J x := by
  have h := LinearMap.mem_ker.mp hx.2
  simp only [pencil, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at h
  simp only [pencil, LinearMap.sub_apply, LinearMap.smul_apply, h, sub_smul]

lemma map_part_le (a b : K) (V : Submodule K X) :
    (part A J V a).map (pencil A J b) ≤ (part A J V a).map J := by
  rintro _ ⟨x, hx, rfl⟩
  rw [part_apply hx]
  exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hx)

lemma map_part_eq {a b : K} (hne : a ≠ b) (V : Submodule K X) :
    (part A J V a).map (pencil A J b) = (part A J V a).map J := by
  refine le_antisymm (map_part_le a b V) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hz : (a - b) ≠ 0 := sub_ne_zero.mpr hne
  have h : (a - b) • J x ∈ (part A J V a).map (pencil A J b) := by
    rw [← part_apply hx]
    exact Submodule.mem_map_of_mem hx
  simpa only [inv_smul_smul₀ hz] using Submodule.smul_mem _ (a - b)⁻¹ h

lemma block_le (V : Submodule K X) (s : Finset K) : block A J V s ≤ V :=
  Finset.sup_le fun _ _ => inf_le_left

lemma map_block_le (b : K) (V : Submodule K X) (s : Finset K) :
    (block A J V s).map (pencil A J b) ≤ (block A J V s).map J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert a s _ ih =>
    simp only [block, Finset.sup_insert, Submodule.map_sup]
    exact sup_le_sup (map_part_le a b V) ih

lemma map_block_eq {b : K} {s : Finset K} (hb : b ∉ s) (V : Submodule K X) :
    (block A J V s).map (pencil A J b) = (block A J V s).map J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert a s _ ih =>
    rw [Finset.mem_insert, not_or] at hb
    simp only [block, Finset.sup_insert, Submodule.map_sup, map_part_eq (A := A) (J := J) (Ne.symm hb.1) V]
    exact congrArg ((part A J V a).map J ⊔ ·) (ih hb.2)

lemma block_good {V : Submodule K X} (hV : D.good V) (s : Finset K) :
    D.good (block A J V s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [block, Finset.sup_empty] using D.bot
  | @insert a s _ ih =>
    rw [block, Finset.sup_insert]
    exact D.sup (D.ker hV a) ih

/-- Charge a single exceptional value to the increase of the J-image.
W is built from previous kernels, using parameters different from a. -/
lemma charge {W V : Submodule K X} {a b : K} (hW : D.good W) (hV : D.good V)
    (hle : W ≤ V) (ha : W.map (pencil A J a) = W.map J)
    (hb : W.map (pencil A J b) ≤ W.map J) :
    D.u (W.map J) + (D.r (part A J V a) - D.r (part A J V b)) ≤
      D.u ((W ⊔ part A J V a).map J) := by
  let S := W ⊔ part A J V a
  have hs : D.good S := D.sup hW (D.ker hV a)
  have hsv : S ≤ V := sup_le hle inf_le_left
  have hpart : part A J S a = part A J V a :=
    le_antisymm (inf_le_inf_right _ hsv) (le_inf le_sup_right inf_le_right)
  have hea : S.map (pencil A J a) = W.map J := by
    refine le_antisymm ?_ (ha ▸ Submodule.map_mono le_sup_left)
    rw [show S = W ⊔ part A J V a from rfl, Submodule.map_sup, ha]
    refine sup_le le_rfl ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker.mp hx.2]
    exact Submodule.zero_mem _
  have heb : S.map (pencil A J b) ≤ S.map J := by
    simp only [S, Submodule.map_sup]
    exact sup_le_sup hb (map_part_le a b V)
  have h1 := D.nullity hs a
  rw [hpart, hea] at h1
  have h2 := D.mono_r (show part A J S b ≤ part A J V b from inf_le_inf_right _ hsv)
  change _ ≤ D.u (S.map J)
  linarith only [h1, h2, D.mono_u heb, D.nullity hs b]

/-- Once the smaller domain has been treated, continue with any larger domain. -/
theorem accumulate {V W : Submodule K X} (hV : D.good V) (hW : D.good W)
    (hle : W ≤ V) {s : Finset K} (b : K)
    (ha : ∀ a ∈ s, W.map (pencil A J a) = W.map J)
    (hb : W.map (pencil A J b) ≤ W.map J) :
    D.u (W.map J) + ∑ a ∈ s, (D.r (part A J V a) - D.r (part A J V b)) ≤
      D.u ((W ⊔ block A J V s).map J) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert a s hn ih =>
    have hh := ih fun c hc => ha c (Finset.mem_insert_of_mem hc)
    have he := ha a (Finset.mem_insert_self _ _)
    have hs := charge D (a := a) (b := b) (D.sup hW (block_good D hV s)) hV
      (sup_le hle (block_le V s))
      (by rw [Submodule.map_sup, Submodule.map_sup, he, map_block_eq hn V])
      (by rw [Submodule.map_sup, Submodule.map_sup]
          exact sup_le_sup hb (map_block_le b V s))
    have ins : W ⊔ block A J V (insert a s) =
        (W ⊔ block A J V s) ⊔ part A J V a := by
      simp only [block, Finset.sup_insert, sup_assoc, sup_comm]
    rw [Finset.sum_insert hn, ins]
    linarith only [hh, hs]

theorem bound {V : Submodule K X} (hV : D.good V) (s : Finset K) (b : K) :
    (∑ a ∈ s, (D.r (part A J V a) - D.r (part A J V b))) ≤
       D.u ((block A J V s).map J) := by
  simpa [D.zero] using
    (accumulate D hV D.bot bot_le (s := s) b (by simp) (by simp))

/-- Separate budgets would lose a factor of two. Nesting the domains
makes them draw from a single budget. -/
theorem mixed {V : Submodule K X} (hV : D.good V) (s t : Finset K)
    (hst : Disjoint s t) (b c : K) :
    (∑ a ∈ s, (D.r (part A J V a) - D.r (part A J V b))) +
    (∑ a ∈ t, (D.r (part A J ⊤ a) - D.r (part A J ⊤ c))) ≤
      D.u (LinearMap.range J) := by
  have h := accumulate D D.top (block_good D hV s) le_top (s := t) c
    (fun a ha => map_block_eq (Finset.disjoint_right.mp hst ha) V)
    (map_block_le c V s)
  exact ((add_le_add (bound D hV s b) le_rfl).trans h).trans
    (D.mono_u LinearMap.map_le_range)

/-- Rank of an output from the solution space, with V the kernel of
the fixed output projection. -/
def readout (V : Submodule K X) (a : K) : ℝ :=
  D.r (part A J ⊤ a) - D.r (part A J V a)

/-- Total absolute error over arbitrary distinct specializations is at most
the image rank of the variable coefficient, even with existential witnesses. -/
theorem sharp {V : Submodule K X} (hV : D.good V) (s : Finset K) (b : K)
    (outer : ∀ a, D.r (part A J ⊤ b) ≤ D.r (part A J ⊤ a))
    (inner : ∀ a, D.r (part A J V b) ≤ D.r (part A J V a)) :
    (∑ a ∈ s, |readout D V a - readout D V b|) ≤ D.u (LinearMap.range J) := by
  classical
  let p := fun a => readout D V a ≤ readout D V b
  have hst : Disjoint (s.filter p) (s.filter (fun a => ¬p a)) := by
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  refine le_trans ?_ (mixed D hV _ _ hst b b)
  apply add_le_add
  · refine Finset.sum_le_sum ?_
    intro a ha
    have h : readout D V a ≤ readout D V b := (Finset.mem_filter.mp ha).2
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    unfold readout
    linarith only [outer a]
  · refine Finset.sum_le_sum ?_
    intro a ha
    have h : readout D V b < readout D V a := lt_of_not_ge (Finset.mem_filter.mp ha).2
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    unfold readout
    linarith only [inner a]

variable {Z : Type*} [AddCommGroup Z] [Module K Z]

/-- A genuine image-rank readout of a projected kernel.
The domain X incorporates the fixed input relations. -/
theorem readout_rank (B : X →ₗ[K] Z) (w : Submodule K Z → ℝ)
    (rankNull : ∀ {S}, D.good S →
       D.r S = D.r (S ⊓ LinearMap.ker B) + w (S.map B)) (a : K) :
    w ((LinearMap.ker (pencil A J a)).map B) = readout D (LinearMap.ker B) a := by
  have h := rankNull (D.ker D.top a)
  simp only [readout, part, top_inf_eq] at h ⊢
  rw [inf_comm (LinearMap.ker B)]
  linarith only [h]

/-- A long orbit contains a parameter with rank near the minimum on
any finite sample. The choices for two domains may be different. -/
theorem near_min {V : Submodule K X} (hV : D.good V)
    (f : ℕ → K) (hf : Function.Injective f)
    (s : Finset K) (hs : s.Nonempty) (ε : ℝ) (hp : 0 < ε) :
    ∃ i, ∀ a ∈ s, D.r (part A J V (f i)) ≤ D.r (part A J V a) + ε := by
  classical
  obtain ⟨c, _, hc⟩ := s.exists_min_image (fun a => D.r (part A J V a)) hs
  suffices ∃ i, D.r (part A J V (f i)) ≤ D.r (part A J V c) + ε by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, fun a ha => hi.trans (add_le_add (hc a ha) le_rfl)⟩
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (D.u (LinearMap.range J) / ε)
  have upper := (bound D hV ((Finset.range n).image f) c).trans
    (D.mono_u LinearMap.map_le_range)
  rw [Finset.sum_image hf.injOn] at upper
  have lower : (∑ _i ∈ Finset.range n, ε) ≤ D.u (LinearMap.range J) := by
    refine le_trans (Finset.sum_le_sum ?_) upper
    intro i _
    linarith only [h i]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at lower
  exact not_lt_of_ge lower ((div_lt_iff₀ hp).mp hn)

/-- Constancy of the projected observation suffices. Neither kernel
rank needs to be assumed constant along the calibration sequence. -/
theorem calibrated {V : Submodule K X} (hV : D.good V) (s : Finset K)
    (f : ℕ → K) (hf : Function.Injective f) (b : K)
    (same : ∀ i, readout D V (f i) = readout D V b) :
    (∑ a ∈ s, |readout D V a - readout D V b|) ≤ D.u (LinearMap.range J) := by
  classical
  by_cases hs : s.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    exact D.zero.symm.le.trans (D.mono_u bot_le)
  by_contra! hn
  let ε := ((∑ a ∈ s, |readout D V a - readout D V b|) - D.u (LinearMap.range J)) /
    ((s.card : ℝ) + 1)
  have den : (0 : ℝ) < s.card + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have hp : 0 < ε := div_pos (sub_pos.mpr hn) den
  have eq : ((s.card : ℝ) + 1) * ε =
      (∑ a ∈ s, |readout D V a - readout D V b|) - D.u (LinearMap.range J) :=
    mul_div_cancel₀ _ den.ne'
  obtain ⟨i, hi⟩ := near_min D D.top f hf s hs ε hp
  obtain ⟨j, hj⟩ := near_min D hV f hf s hs ε hp
  let p := fun a => readout D V a ≤ readout D V b
  have hst : Disjoint (s.filter p) (s.filter (fun a => ¬p a)) := by
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have budget : (∑ a ∈ s, (|readout D V a - readout D V b| - ε)) ≤
      D.u (LinearMap.range J) := by
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    refine le_trans ?_ (mixed D hV _ _ hst (f i) (f j))
    apply add_le_add
    · refine Finset.sum_le_sum ?_
      intro a ha
      have h : readout D V a ≤ readout D V b := (Finset.mem_filter.mp ha).2
      rw [abs_of_nonpos (sub_nonpos.mpr h), ← same i]
      unfold readout
      linarith only [hi a (Finset.mem_filter.mp ha).1]
    · refine Finset.sum_le_sum ?_
      intro a ha
      have h : readout D V b < readout D V a := lt_of_not_ge (Finset.mem_filter.mp ha).2
      rw [abs_of_nonneg (sub_nonneg.mpr h.le), ← same j]
      unfold readout
      linarith only [hj a (Finset.mem_filter.mp ha).1]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at budget
  linarith only [eq, budget, hp]

end Graviterra.ScalarPencil
end

/-!
# Graviterra · Projected specialization

The algebraic estimate in Section 4 of *Scalar exchange in the
seven-reading Gaussian geometry* works over an arbitrary field.
The domain X incorporates the fixed constraints. At scalar a,
only the B-image of the solutions of A x = a • J x is observed.

The ranks r, u, w take real values and are needed only on the
indicated subspaces. The set of distinguished domains is described
by good. If the same observed rank as at b occurs on an infinite
injective sequence, the sum of absolute deviations on every finite
set costs at most the rank of the input map J. Equality holds for
the fixed-space test A = J when B has the same kernel as J, b differs
from one and the sample contains one.
-/

namespace Graviterra.Exchange

theorem projected_specialization
    {K X Y Z : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]
    (A J : X →ₗ[K] Y) (B : X →ₗ[K] Z)
    (r : Submodule K X → ℝ) (u : Submodule K Y → ℝ) (w : Submodule K Z → ℝ)
    (good : Submodule K X → Prop)
    (mr : Monotone r) (mu : Monotone u) (zero : u ⊥ = 0)
    (bot : good ⊥) (top : good ⊤)
    (add : ∀ {S T}, good S → good T → good (S ⊔ T))
    (cut : ∀ {S}, good S → ∀ a : K, good (S ⊓ LinearMap.ker (A - a • J)))
    (nullity : ∀ {S}, good S → ∀ a : K,
      r S = r (S ⊓ LinearMap.ker (A - a • J)) + u (S.map (A - a • J)))
    (out : ∀ {S}, good S → r S = r (S ⊓ LinearMap.ker B) + w (S.map B))
    (hidden : good (LinearMap.ker B))
    (b : K) (f : ℕ → K) (inj : Function.Injective f)
    (same : ∀ i, w ((LinearMap.ker (A - f i • J)).map B) =
      w ((LinearMap.ker (A - b • J)).map B))
    (s : Finset K) :
    let R (a : K) := w ((LinearMap.ker (A - a • J)).map B)
    let E := ∑ a ∈ s, |R a - R b|
    E ≤ u (LinearMap.range J) ∧
      (A = J → LinearMap.ker B = LinearMap.ker J → b ≠ 1 → 1 ∈ s →
        E = u (LinearMap.range J)) := by
  let D : Graviterra.ScalarPencil.Data A J :=
    ⟨good, r, u, mr, mu, zero, bot, top, add, cut, nullity⟩
  let R (a : K) := w ((LinearMap.ker (A - a • J)).map B)
  have read (a : K) : R a = Graviterra.ScalarPencil.readout D (LinearMap.ker B) a :=
    Graviterra.ScalarPencil.readout_rank D B w out a
  have calibrated (i) : Graviterra.ScalarPencil.readout D (LinearMap.ker B) (f i) =
      Graviterra.ScalarPencil.readout D (LinearMap.ker B) b := (read (f i)).symm.trans ((same i).trans (read b))
  have upper : (∑ a ∈ s, |R a - R b|) ≤ u (LinearMap.range J) := by
    simp only [read]
    exact Graviterra.ScalarPencil.calibrated D hidden s f inj b calibrated
  refine ⟨upper, fun hA hB hb hs => le_antisymm upper ?_⟩
  have base : LinearMap.ker (A - b • J) = LinearMap.ker J := by
    rw [hA, show J - b • J = (1 - b) • J by rw [sub_smul, one_smul],
      LinearMap.ker_smul J _ (sub_ne_zero.mpr (Ne.symm hb))]
  have refZero : R b = 0 := by
    have h := out (cut top b)
    simp only [top_inf_eq, base, hB, inf_idem] at h
    unfold R
    rw [base]
    linarith only [h]
  have fixed : R 1 = u (LinearMap.range J) := by
    have h₁ := nullity top 0
    have h₂ := out top
    simp only [zero_smul, sub_zero, top_inf_eq, hA, Submodule.map_top] at h₁
    simp only [top_inf_eq, hB, Submodule.map_top] at h₂
    simp only [R, hA, one_smul, sub_self, LinearMap.ker_zero, Submodule.map_top]
    linarith only [h₁, h₂]
  have oneTerm := Finset.single_le_sum (f := fun a => |R a - R b|) (fun _ _ => abs_nonneg _) hs
  have le : u (LinearMap.range J) ≤ |R 1 - R b| := by
    rw [refZero, fixed, sub_zero]
    exact le_abs_self _
  exact le.trans oneTerm

end Graviterra.Exchange
