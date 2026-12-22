import Mathlib.MeasureTheory.Measure.Content
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Selection on compact sets of rank tables

The coordinates are solution tests.  The type of tests can be uncountable.
The class of realizable tables, conditioning data and the connection between
distinguished ranks and solution diagrams are explicit inputs.
-/

noncomputable section
open Set
namespace Gaussian.Selection

abbrev Table (ι : Type*) := ι → ℝ

variable {ι : Type*} {C : Set (Table ι)}

/-- If a proper mixture dominates the current maximum it has two maximizers. -/
theorem mixture_rigidity {p q x y z : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hy : y ≤ x) (hz : z ≤ x) (h : x ≤ p * y + q * z) : y = x ∧ z = x := by
  have he : p * x + q * x = x := by rw [← add_mul, hpq, one_mul]
  constructor
  · exact hy.eq_or_lt.resolve_right fun hlt =>
      (not_lt_of_ge h) ((add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hp)
        (mul_le_mul_of_nonneg_left hz hq.le)).trans_eq he)
  · exact hz.eq_or_lt.resolve_right fun hlt =>
      (not_lt_of_ge h) ((add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hy hp.le)
        (mul_lt_mul_of_pos_left hlt hq)).trans_eq he)

section Compact

variable (R : Table ι → Table ι → Prop)

/-- The set retains both endpoints of any permitted comparison. -/
def Stable (C F : Set (Table ι)) : Prop :=
  ∀ ⦃x⦄, x ∈ F → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C → ∀ ⦃p q : ℝ⦄,
    0 < p → 0 < q → p + q = 1 → R x (p • y + q • z) → y ∈ F ∧ z ∈ F

/-- A score which cannot decrease on average under permitted comparisons. -/
def Improving (C : Set (Table ι)) (f : Table ι → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ C → ∀ ⦃p q : ℝ⦄,
    0 < p → 0 < q → p + q = 1 → R x (p • y + q • z) → f x ≤ p * f y + q * f z

private theorem stable_argmax {F : Set (Table ι)} (hF : F ⊆ C) (h : Stable R C F)
    {f : Table ι → ℝ} (hi : Improving R C f) {m : Table ι} (hm : IsMaxOn f F m) :
    Stable R C (F ∩ {x | f m ≤ f x}) := by
  intro x hx y hy z hz p q hp hq hpq hr
  obtain ⟨hyF, hzF⟩ := h hx.1 hy hz hp hq hpq hr
  obtain ⟨ey, ez⟩ := mixture_rigidity hp hq hpq (isMaxOn_iff.mp hm y hyF)
    (isMaxOn_iff.mp hm z hzF) (le_trans hx.2 (hi (hF hx.1) hy hz hp hq hpq hr))
  exact ⟨⟨hyF, ey.ge⟩, ⟨hzF, ez.ge⟩⟩

/-- Compactness at limit stages.  No enumeration of all tests is needed. -/
private theorem minimal_stable {A : Set (Table ι)} (hc : IsCompact A)
    (hn : A.Nonempty) (hs : Stable R C A) :
    ∃ F, Minimal (fun F => F ⊆ A ∧ F.Nonempty ∧ IsClosed F ∧ Stable R C F) F := by
  let B : Set (Set (Table ι)) := {F | F ⊆ A ∧ F.Nonempty ∧ IsClosed F ∧ Stable R C F}
  refine zorn_superset B fun K hK hchain => ?_
  obtain rfl | hne := K.eq_empty_or_nonempty
  · exact ⟨A, ⟨Subset.rfl, hn, hc.isClosed, hs⟩, fun _ h => False.elim h⟩
  obtain ⟨G, hG⟩ := hne
  refine ⟨⋂₀ K, ⟨(sInter_subset_of_mem hG).trans (hK hG).1, ?_,
    isClosed_sInter fun _ ht => (hK ht).2.2.1, ?_⟩, fun _ ht => sInter_subset_of_mem ht⟩
  · letI : Nonempty (↥K) := ⟨⟨G, hG⟩⟩
    rw [sInter_eq_iInter]
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ (fun t u => ?_)
      (fun t => (hK t.mem).2.1)
      (fun t => hc.of_isClosed_subset (hK t.mem).2.2.1 (hK t.mem).1)
      (fun t => (hK t.mem).2.2.1)
    rcases hchain.total t.mem u.mem with htu | hut
    · exact ⟨t, Subset.rfl, htu⟩
    · exact ⟨u, hut, Subset.rfl⟩
  · intro x hx y hy z hz p q hp hq hpq hr
    have hboth := fun F (hF : F ∈ K) =>
      (hK hF).2.2.2 (mem_sInter.mp hx F hF) hy hz hp hq hpq hr
    exact ⟨mem_sInter.mpr fun F hF => (hboth F hF).1,
      mem_sInter.mpr fun F hF => (hboth F hF).2⟩

/-- The simultaneous choice.  Equality as comparison gives an extreme
maximizer. Coordinatewise inequality also rules out all improving mixtures. -/
theorem select_max (hR : ∀ {x y}, R x y → x ≤ y)
    (hc : IsCompact C) (hn : C.Nonempty) {f : Table ι → ℝ}
    (hf : ContinuousOn f C) (hi : Improving R C f) :
    ∃ x ∈ C, IsMaxOn f C x ∧ Stable R C {x} := by
  obtain ⟨m, hm, hmax⟩ := hc.exists_isMaxOn hn hf
  let A := C ∩ {x | f m ≤ f x}
  have hA : A ⊆ C := inter_subset_left
  have hAc : IsCompact A := hc.of_isClosed_subset (hc.isClosed.isClosed_le continuousOn_const hf) hA
  have hAs : Stable R C A :=
    stable_argmax R Subset.rfl (fun _ _ _ hy _ hz _ _ _ _ _ _ => ⟨hy, hz⟩) hi hmax
  obtain ⟨F, hF⟩ := minimal_stable R hAc ⟨m, hm, show f m ≤ f m from le_rfl⟩ hAs
  obtain ⟨hFA, ⟨x, hx⟩, hclosed, hs⟩ := hF.prop
  have hFC := hFA.trans hA
  have hconst : ∀ y ∈ F, ∀ z ∈ F, ∀ i, y i ≤ z i := by
    intro y hy z hz i
    obtain ⟨w, hw, hwmax⟩ := (hc.of_isClosed_subset hclosed hFC).exists_isMaxOn
      ⟨x, hx⟩ (continuous_apply i).continuousOn
    have hi' : Improving R C (fun t => t i) := by
      intro t _ a _ b _ p q _ _ _ hr
      exact hR hr i
    have he : F = F ∩ {t | w i ≤ t i} :=
      hF.eq_of_ge ⟨inter_subset_left.trans hFA, ⟨w, hw, show w i ≤ w i from le_rfl⟩,
        hclosed.inter (isClosed_le continuous_const (continuous_apply _)),
        stable_argmax R hFC hs hi' hwmax⟩ inter_subset_left
    have hz' : z ∈ F ∩ {t | w i ≤ t i} := he ▸ hz
    exact le_trans (isMaxOn_iff.mp hwmax y hy) hz'.2
  have he : F = {x} := eq_singleton_iff_unique_mem.mpr
    ⟨hx, fun y hy => le_antisymm (hconst y hy x hx) (hconst x hx y hy)⟩
  exact ⟨x, hFC hx, isMaxOn_iff.mpr fun y hy =>
    le_trans (isMaxOn_iff.mp hmax y hy) (hFA hx).2, he ▸ hs⟩

end Compact

/-- One selected profile works for every possible pair of restrictions and
quotients, even if the class is not convex. -/
theorem select (hc : IsCompact C) (hn : C.Nonempty) :
    ∃ x ∈ C, Stable (· ≤ ·) C {x} := by
  obtain ⟨x, hx, _, h⟩ := select_max (· ≤ ·) (fun h => h) hc hn
    (continuous_const (y := 0)).continuousOn (by intro _ _ _ _ _ _ _ _ _ _ _ _; simp)
  exact ⟨x, hx, h⟩

#print axioms select_max
#print axioms select

/-- Normalize (3), keeping the original masses in the hypotheses. -/
theorem normalize {x r q : Table ι} {a s : ℝ} (hs : 0 < s) (ha : s < a)
    (h : ∀ i, a * x i ≤ s * r i + (a-s) * q i) :
    0 < s / a ∧ 0 < (a-s) / a ∧ s / a + (a-s) / a = 1 ∧
      x ≤ (s / a) • r + ((a-s) / a) • q := by
  have hpos := hs.trans ha
  refine ⟨div_pos hs hpos, div_pos (sub_pos.mpr ha) hpos, ?_, ?_⟩
  · rw [← add_div, add_sub_cancel, div_self hpos.ne']
  · intro i
    change x i ≤ s / a * r i + (a-s) / a * q i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hpos, mul_comm]
    exact h i

/-- All nontrivial conditional tables coincide with the same selected table. -/
theorem selected_conditionals {x r q : Table ι} (hx : Stable (· ≤ ·) C {x})
    (hr : r ∈ C) (hq : q ∈ C) {a s : ℝ} (hs : 0 < s) (ha : s < a)
    (h : ∀ i, a * x i ≤ s * r i + (a-s) * q i) : r = x ∧ q = x := by
  obtain ⟨hp, hp', he, hd⟩ := normalize hs ha h
  exact hx (mem_singleton x) hr hq hp hp' he hd

section Diagrams

variable {K X Y X' Y' : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y']

/-- Passing a homogeneous system through a commuting square gives an
inclusion in the new solution space.  Equality need not follow. -/
theorem map_solutions_le (U : Submodule K X) (V : Submodule K X')
    (u : X →ₗ[K] X') (v : Y →ₗ[K] Y') (π : X →ₗ[K] Y) (π' : X' →ₗ[K] Y')
    (comm : ∀ x, π' (u x) = v (π x)) (h : U.map u ≤ V) :
    (U ⊓ LinearMap.ker π).map u ≤ V ⊓ LinearMap.ker π' := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨h (Submodule.mem_map_of_mem hx.1), LinearMap.mem_ker.mpr ?_⟩
  rw [comm, LinearMap.mem_ker.mp hx.2, map_zero]

/-- The local rank identities needed at a single solution test.  The
functions only need the stated properties on distinguished subspaces. -/
structure RankedProjection (u : X →ₗ[K] X') (D : Submodule K X) (H : Submodule K X')
    (d : Submodule K X → ℝ) (d' : Submodule K X' → ℝ)
    (a s x r q : ℝ) : Prop where
  included : D.map u ≤ H
  strict : D.map u < H → d' (D.map u) < d' H
  subtraction : d D = d (D ⊓ LinearMap.ker u) + d' (D.map u)
  copies : d D = a * x
  restriction : d (D ⊓ LinearMap.ker u) = s * r
  quotient : d' H = (a-s) * q

variable {u : X →ₗ[K] X'} {D : Submodule K X} {H : Submodule K X'}
  {d : Submodule K X → ℝ} {d' : Submodule K X' → ℝ} {a s x r q : ℝ}

/-- Equation (3) and its exact equality criterion. -/
theorem RankedProjection.defect (h : RankedProjection u D H d d' a s x r q) :
    s * r + (a-s) * q - a * x = d' H - d' (D.map u) ∧
    a * x ≤ s * r + (a-s) * q ∧ (a * x = s * r + (a-s) * q ↔ D.map u = H) := by
  rw [← h.copies, h.subtraction, h.restriction, ← h.quotient]
  have he := h.included.eq_or_lt
  have hle : d' (D.map u) ≤ d' H := he.elim (fun e => by rw [e]) (fun lt => (h.strict lt).le)
  refine ⟨by ring, add_le_add_right hle _, ?_⟩
  rw [add_right_inj]
  exact ⟨fun e => he.resolve_right (fun lt => (h.strict lt).ne e), fun e => by rw [e]⟩

/-- Correct an arbitrary witness by lifting a witness for the augmented
system.  This is the step from equation tests to projected constructions. -/
theorem lift_output (π : X →ₗ[K] Y) (π' : X' →ₗ[K] Y') (v : Y →ₗ[K] Y')
    (comm : ∀ x, π' (u x) = v (π x)) (h : D.map u ≤ H)
    (hlift : (D ⊓ LinearMap.ker π).map u = H ⊓ LinearMap.ker π') :
    D.map π ⊓ LinearMap.ker v = (D ⊓ LinearMap.ker u).map π := by
  apply le_antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    have hu : u x ∈ H ⊓ LinearMap.ker π' := by
      refine ⟨h (Submodule.mem_map_of_mem hx), LinearMap.mem_ker.mpr ?_⟩
      rw [comm, LinearMap.mem_ker.mp hy]
    rw [← hlift] at hu
    obtain ⟨e, he, heu⟩ := Submodule.mem_map.mp hu
    refine Submodule.mem_map.mpr ⟨x-e, ⟨D.sub_mem hx he.1, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
    · rw [map_sub, heu, sub_self]
    · rw [map_sub, LinearMap.mem_ker.mp he.2, sub_zero]
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨Submodule.mem_map_of_mem hx.1, LinearMap.mem_ker.mpr ?_⟩
    rw [← comm, LinearMap.mem_ker.mp hx.2, map_zero]

/-- Formula (4) for every supplied commuting output diagram at one selected
profile.  Tests i and j stand for D and D intersected with the output kernel.
The rank of a projected output is computed by rank subtraction. -/
theorem selected_box {t tR tQ : Table ι} (ht : Stable (· ≤ ·) C {t})
    (hr : tR ∈ C) (hq : tQ ∈ C) (hs : 0 < s) (ha : s < a)
    (hineq : ∀ k, a * t k ≤ s * tR k + (a-s) * tQ k)
    (π : X →ₗ[K] Y) (π' : X' →ₗ[K] Y') (v : Y →ₗ[K] Y')
    (comm : ∀ x, π' (u x) = v (π x)) (i j : ι)
    (hD : RankedProjection u D H d d' a s (t i) (tR i) (tQ i))
    (hE : RankedProjection u (D ⊓ LinearMap.ker π) (H ⊓ LinearMap.ker π')
      d d' a s (t j) (tR j) (tQ j))
    (rank : Submodule K Y → ℝ)
    (hπ : rank ((D ⊓ LinearMap.ker u).map π) =
      d (D ⊓ LinearMap.ker u) - d ((D ⊓ LinearMap.ker u) ⊓ LinearMap.ker π)) :
    rank (D.map π ⊓ LinearMap.ker v) = s * (t i - t j) := by
  obtain ⟨rfl, rfl⟩ := selected_conditionals ht hr hq hs ha hineq
  have hlift := hE.defect.2.2.mp (by ring)
  rw [lift_output π π' v comm hD.included hlift, hπ, inf_right_comm,
    hD.restriction, hE.restriction, mul_sub]

#print axioms RankedProjection.defect
#print axioms lift_output
#print axioms selected_box

end Diagrams

section Theory
variable {B O : Type*}

/-- Interface to the realizations in §§1–4. A block b specifies the reserved
construction S, including its support. Outputs use the remaining coordinates.
All term ranks are continuous linear readouts on solution tables, as given by
subtraction in (1). Rows 'sol' and 'image' refer to D and vC respectively. -/
structure Data (C : Set (Table ι)) (B O : Type*) where
  arity : B → ℝ
  mass : B → Table ι →L[ℝ] ℝ
  term : O → Table ι →L[ℝ] ℝ
  box : B → O → Table ι →L[ℝ] ℝ
  sol : ι → O
  image : ι → O
  cost : ι → ℝ
  copy : ι → B
  solution : ∀ x ∈ C, ∀ i, term (sol i) x = x i
  column_sum : ∀ x ∈ C, ∀ i, term (sol i) x + term (image i) x = cost i
  relocate : ∀ x ∈ C, ∀ i, mass (copy i) x = x i

namespace Data
variable (M : Data C B O)

/-- The affine defect after eliminating the conditional tables. -/
def gap (b : B) (i : ι) : Table ι →L[ℝ] ℝ :=
  M.box b (M.sol i) + M.box b (M.image i) - M.cost i • M.mass b

def face : Set (Table ι) := {x ∈ C | ∀ b i, M.gap b i x = 0}

def independent : Set (Table ι) :=
  {x ∈ C | ∀ b o, M.box b o x = M.mass b x * M.term o x}

/-- The exact information used about a conditioning pair. For s=0 or s=a
the original table can serve as both endpoints. The last implication is the
output lifting step, proved for commuting diagrams in 'lift_output'. -/
structure Split (x : Table ι) (b : B) (r q : Table ι) : Prop where
  restrict_mem : r ∈ C
  quotient_mem : q ∈ C
  lo : 0 ≤ M.mass b x
  hi : M.mass b x ≤ M.arity b
  nonneg : ∀ i, 0 ≤ M.gap b i x
  balance : ∀ i, M.gap b i x =
    M.mass b x * r i + (M.arity b - M.mass b x) * q i - M.arity b * x i
  restricted : ∀ i, M.box b (M.sol i) x = M.mass b x * r i
  projected : (∀ i, M.gap b i x = 0) → ∀ o, M.box b o x = M.mass b x * M.term o r
  full : M.mass b x = M.arity b → r = x
  zero : M.mass b x = 0 → q = x

/-- Closure of the input class under the two conditional constructions,
including the required rank comparison and the output lifting rule. -/
def Conditions : Prop := ∀ x ∈ C, ∀ b, ∃ r q, M.Split x b r q

variable {M} {x r q : Table ι} {b : B}

theorem Split.comparison (h : M.Split x b r q) (i : ι) :
    M.arity b * x i ≤ M.mass b x * r i + (M.arity b - M.mass b x) * q i :=
  sub_nonneg.mp ((h.balance i) ▸ h.nonneg i)

theorem Split.trivial_gap (h : M.Split x b r q) (e : M.mass b x = 0 ∨ M.mass b x = M.arity b)
    (i : ι) : M.gap b i x = 0 := by
  rw [h.balance]
  rcases e with e | e
  · rw [h.zero e, e]
    ring
  · rw [h.full e, e]
    ring

theorem Split.no_gain (h : M.Split x b r q) (hx : Stable (· ≤ ·) C {x}) :
    ∀ i, M.gap b i x = 0 := by
  rcases h.lo.eq_or_lt with he | hs
  · exact h.trivial_gap (.inl he.symm)
  rcases h.hi.eq_or_lt with he | ha
  · exact h.trivial_gap (.inr he)
  obtain ⟨hr, hq⟩ := selected_conditionals hx h.restrict_mem h.quotient_mem hs ha h.comparison
  intro i
  rw [h.balance, hr, hq]
  ring

theorem Split.factor (h : M.Split x b r q) (hx : Stable (· ≤ ·) C {x}) (o : O) :
    M.box b o x = M.mass b x * M.term o x := by
  rw [h.projected (h.no_gain hx)]
  rcases h.lo.eq_or_lt with he | hs
  · rw [← he, zero_mul, zero_mul]
  rcases h.hi.eq_or_lt with he | ha
  · rw [h.full he]
  rw [(selected_conditionals hx h.restrict_mem h.quotient_mem hs ha h.comparison).1]

theorem Conditions.factor (h : M.Conditions) (hx : x ∈ C) (hs : Stable (· ≤ ·) C {x}) :
    x ∈ M.independent := by
  refine ⟨hx, fun b o => ?_⟩
  obtain ⟨_, _, hspl⟩ := h x hx b
  exact hspl.factor hs o

/-- One independent maximizer, with no countability or convexity assumption. -/
theorem optimize (h : M.Conditions) (hc : IsCompact C) (hn : C.Nonempty)
    {f : Table ι → ℝ} (hf : ContinuousOn f C) (hi : Improving (· ≤ ·) C f) :
    ∃ x ∈ M.independent, IsMaxOn f C x := by
  obtain ⟨x, hx, hmax, hs⟩ := select_max (· ≤ ·) (fun e => e) hc hn hf hi
  exact ⟨x, h.factor hx hs, hmax⟩

theorem exists_independent (h : M.Conditions) (hc : IsCompact C) (hn : C.Nonempty) :
    M.independent.Nonempty := by
  obtain ⟨x, hx, hs⟩ := select hc hn
  exact ⟨x, h.factor hx hs⟩

theorem independent_subset (M : Data C B O) : M.independent ⊆ M.face := by
  intro t ht
  refine ⟨ht.1, fun b i => ?_⟩
  simp only [gap, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ht.2 b, ← mul_add, M.column_sum t ht.1]
  ring

theorem compact_face (M : Data C B O) (hc : IsCompact C) : IsCompact M.face := by
  unfold face
  simp only [setOf_and, setOf_forall]
  exact hc.inter_right (isClosed_iInter fun b => isClosed_iInter fun i =>
    isClosed_eq (M.gap b i).continuous continuous_const)

theorem compact_independent (M : Data C B O) (hc : IsCompact C) : IsCompact M.independent := by
  unfold independent
  simp only [setOf_and, setOf_forall]
  exact hc.inter_right (isClosed_iInter fun b => isClosed_iInter fun o =>
    isClosed_eq (M.box b o).continuous ((M.mass b).continuous.mul (M.term o).continuous))

theorem convex_face (M : Data C B O) (hv : Convex ℝ C) : Convex ℝ M.face := by
  intro t ht y hy p q hp hq hpq
  refine ⟨hv ht.1 hy.1 hp hq hpq, fun b i => ?_⟩
  simp [map_add, map_smul, ht.2 b i, hy.2 b i]

theorem extreme_face (h : M.Conditions) : IsExtreme ℝ C M.face := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  rintro t ht y hy _ hx ⟨p, q, hp, hq, hpq, rfl⟩
  refine ⟨ht, fun b i => ?_⟩
  obtain ⟨_, _, hs⟩ := h t ht b
  obtain ⟨_, _, hs'⟩ := h y hy b
  have e := hx.2 b i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
  exact (hs.nonneg i).eq_or_lt.resolve_right (fun lt =>
    (add_pos_of_pos_of_nonneg (mul_pos hp lt) (mul_nonneg hq.le (hs'.nonneg i))).ne' e) |>.symm

#print axioms optimize
#print axioms extreme_face

/-- Select relative to the coordinatewise upper bounds on a given profile.
Only the average of the two conditionals has to satisfy those bounds. -/
theorem dominates (h : M.Conditions) (hc : IsCompact C) (hv : Convex ℝ C) (hx : x ∈ C) :
    ∃ t ∈ M.face, x ≤ t := by
  obtain ⟨t, ht, hs⟩ := select (hc.inter_right (isClosed_Ici (a := x)))
    ⟨x, hx, show x ≤ x from le_rfl⟩
  refine ⟨t, ⟨ht.1, fun b i => ?_⟩, ht.2⟩
  obtain ⟨r, q, hp⟩ := h t ht.1 b
  rcases hp.lo.eq_or_lt with e | hpos
  · exact hp.trivial_gap (.inl e.symm) i
  rcases hp.hi.eq_or_lt with e | hlt
  · exact hp.trivial_gap (.inr e) i
  obtain ⟨ha, hb, hab, hd⟩ := normalize hpos hlt hp.comparison
  let y := (M.mass b t / M.arity b) • r + ((M.arity b - M.mass b t) / M.arity b) • q
  have hy : y ∈ C ∩ Ici x :=
    ⟨hv hp.restrict_mem hp.quotient_mem ha.le hb.le hab, le_trans ht.2 hd⟩
  have ey : y = t :=
    (hs (mem_singleton t) hy hy ha hb hab (by rw [← add_smul, hab, one_smul]; exact hd)).1
  have e := congrFun ey i
  change M.mass b t / M.arity b * r i + (M.arity b - M.mass b t) / M.arity b * q i = t i at e
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (hpos.trans hlt).ne'] at e
  rw [hp.balance, e, mul_comm, sub_self]

/-- At an extreme point of the zero set, every genuine decomposition is
trivial, so the restriction rank equals the original rank for each output. -/
theorem extreme_subset (h : M.Conditions) : M.face.extremePoints ℝ ⊆ M.independent := by
  intro t ht
  have he := (extreme_face h).extremePoints_subset_extremePoints ht
  refine ⟨ht.1.1, fun b o => ?_⟩
  obtain ⟨r, q, hs⟩ := h t ht.1.1 b
  rw [hs.projected (ht.1.2 b)]
  rcases hs.lo.eq_or_lt with e | hpos
  · rw [← e, zero_mul, zero_mul]
  rcases hs.hi.eq_or_lt with e | hlt
  · rw [hs.full e]
  obtain ⟨ha, hb, hab, _⟩ := normalize hpos hlt hs.comparison
  have er : r = t := by
    refine he.2 hs.restrict_mem hs.quotient_mem ⟨_, _, ha, hb, hab, ?_⟩
    funext i
    change M.mass b t / M.arity b * r i + (M.arity b - M.mass b t) / M.arity b * q i = t i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (hpos.trans hlt).ne',
      mul_comm (t i)]
    exact sub_eq_zero.mp ((hs.balance i).symm.trans (ht.1.2 b i))
  rw [er]

/-- A compact table class admits extreme maximizers of linear objectives.
Apply the same compact selection argument with equality as comparison. -/
theorem extreme_max (hc : IsCompact C) (hn : C.Nonempty) (f : Table ι →L[ℝ] ℝ) :
    ∃ t ∈ C.extremePoints ℝ, IsMaxOn f C t := by
  have hi : Improving Eq C f := by
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl
    simp [map_add, map_smul]
  obtain ⟨t, ht, hmax, hs⟩ := select_max Eq (fun e => e.le) hc hn f.continuous.continuousOn hi
  refine ⟨t, ⟨ht, ?_⟩, hmax⟩
  rintro y hy z hz ⟨p, q, hp, hq, hpq, he⟩
  exact (hs (mem_singleton t) hy hz hp hq hpq he.symm).1

/-- Krein–Milman for this face via linear separation, using the preceding
extreme maximizer lemma. -/
theorem closed_hull (h : M.Conditions) (hc : IsCompact C) (hv : Convex ℝ C) :
    closure (convexHull ℝ M.independent) = M.face := by
  apply Subset.antisymm
  · exact closure_minimal (convexHull_min M.independent_subset (M.convex_face hv))
      (M.compact_face hc).isClosed
  intro t ht
  by_contra hn
  obtain ⟨f, a, hlt, hgt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ M.independent).closure isClosed_closure hn
  obtain ⟨z, hz, hzmax⟩ := extreme_max (M.compact_face hc) ⟨t, ht⟩ f
  have hza := hlt z (subset_closure (subset_convexHull ℝ _ (extreme_subset h hz)))
  exact hza.not_ge (le_trans hgt.le (isMaxOn_iff.mp hzmax t ht))

/-- Diagonal second moment, obtained from a disjoint relocated copy. -/
def square (M : Data C B O) (i : ι) := M.box (M.copy i) (M.sol i)

theorem square_eq (ht : x ∈ M.independent) (i : ι) : M.square i x = (x i)^2 := by
  rw [square, ht.2, M.relocate x ht.1, M.solution x ht.1, sq]

/-- Every supporting line to the square lies below the diagonal moment on
the entire face, because its difference has an extreme maximizer. -/
theorem square_le (h : M.Conditions) (hc : IsCompact C) (ht : x ∈ M.face) (i : ι) :
    (x i)^2 ≤ M.square i x := by
  let f := (2 * x i) • M.term (M.sol i) - M.square i
  obtain ⟨z, hz, hm⟩ := extreme_max (M.compact_face hc) ⟨x, ht⟩ f
  have e := isMaxOn_iff.mp hm x ht
  simp only [f, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    M.solution x ht.1, M.solution z hz.1.1, square_eq (extreme_subset h hz) i] at e
  nlinarith [sq_nonneg (x i - z i)]

/-- Independence implies extremality by the equality case of the strictly
convex square, without using any measure representation. -/
theorem extreme_eq (h : M.Conditions) (hc : IsCompact C) :
    M.face.extremePoints ℝ = M.independent := by
  apply Subset.antisymm (extreme_subset h)
  intro t ht
  refine ⟨M.independent_subset ht, ?_⟩
  rintro y hy z hz ⟨p, q, hp, hq, hpq, e⟩
  funext i
  have ei := congrFun e i
  change p * y i + q * z i = t i at ei
  have es := congrArg (M.square i) e
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, square_eq ht] at es
  have hb : p * (y i)^2 + q * (z i)^2 ≤ (t i)^2 :=
    (add_le_add (mul_le_mul_of_nonneg_left (square_le h hc hy i) hp.le)
      (mul_le_mul_of_nonneg_left (square_le h hc hz i) hq.le)).trans_eq es
  by_contra hne
  have hpos := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hnon := mul_nonneg hq.le (sq_nonneg (z i - t i))
  linarith [congrArg (fun a : ℝ => a * t i * 2) ei,
    congrArg (fun a : ℝ => a * (t i)^2) hpq]

#print axioms dominates
#print axioms closed_hull
#print axioms extreme_eq


/-- Quantitative failure of independence somewhere in the class whenever
one solution rank has nonzero range. -/
theorem variance (h : M.Conditions) (hc : IsCompact C) (hv : Convex ℝ C)
    (hn : C.Nonempty) (i : ι) :
    ∃ l ∈ C, ∃ u ∈ C, ∃ t ∈ C, IsMinOn (fun x => x i) C l ∧
      IsMaxOn (fun x => x i) C u ∧ (u i - l i)^2 / 4 ≤ M.square i t - (t i)^2 := by
  obtain ⟨l, hl, hmin⟩ := hc.exists_isMinOn hn (continuous_apply i).continuousOn
  obtain ⟨u, hu, hmax⟩ := optimize h hc hn (continuous_apply i).continuousOn
    (by intro _ _ _ _ _ _ _ _ _ _ _ hd; exact hd i)
  obtain ⟨r, q, hs⟩ := h l hl (M.copy i)
  have hlo : (l i)^2 ≤ M.square i l := by
    rw [square, hs.restricted, M.relocate l hl, sq]
    exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin r hs.restrict_mem)
      (M.relocate l hl i ▸ hs.lo)
  let a : ℝ := 1 / 2
  have ha : 0 ≤ a := by norm_num [a]
  have he : a + a = 1 := by norm_num [a]
  refine ⟨l, hl, u, hu.1, a • l + a • u, hv hl hu.1 ha ha he, hmin, hmax, ?_⟩
  rw [map_add, map_smul, map_smul, square_eq hu]
  change (u i - l i)^2 / 4 ≤ a * M.square i l + a * (u i)^2 - (a * l i + a * u i)^2
  unfold a
  linarith

theorem universal_iff_unique (h : M.Conditions) (hc : IsCompact C) (hv : Convex ℝ C)
    (hn : C.Nonempty) : C ⊆ M.independent ↔ ∃! t, t ∈ C := by
  constructor
  · intro hall
    obtain ⟨x, hx⟩ := hn
    refine ⟨x, hx, fun y hy => ?_⟩
    funext i
    obtain ⟨l, _, u, _, t, ht, hl, hu, hv'⟩ := variance h hc hv ⟨x, hx⟩ i
    rw [square_eq (hall ht), sub_self] at hv'
    have he : u i = l i := by
      by_contra hne
      exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by norm_num : (0:ℝ) < 4)).not_ge hv'
    have lower := isMinOn_iff.mp hl
    have upper := isMaxOn_iff.mp hu
    exact le_antisymm ((upper y hy).trans (he.le.trans (lower x hx)))
      ((upper x hx).trans (he.le.trans (lower y hy)))
  · intro hone
    obtain ⟨x, hx⟩ := exists_independent h hc hn
    intro y hy
    rwa [hone.unique hy hx.1]

open Filter

/-- A nonnegative linear combination of solution ranks plus a constant
cannot decrease on average under coordinatewise improvement. -/
theorem positive_score (s : Finset ι) (w : ι → ℝ) (c : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    Improving (· ≤ ·) C (fun t => c + ∑ i ∈ s, w i * t i) := by
  intro x _ y _ z _ p q _ _ hpq hd
  have hsum : (∑ i ∈ s, w i * x i) ≤
      ∑ i ∈ s, (p * (w i * y i) + q * (w i * z i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hdi : x i ≤ p * y i + q * z i := hd i
    exact (mul_le_mul_of_nonneg_left hdi (hw i hi)).trans_eq (by ring)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith [congrArg (fun a : ℝ => a * c) hpq]

/-- Section 7 for any objective uniformly approximated on the class by
positive combinations of solution ranks and arbitrary constants. -/
theorem optimize_limit (h : M.Conditions) (hc : IsCompact C) (hn : C.Nonempty)
    (f : Table ι → ℝ) (s : ℕ → Finset ι) (w : ℕ → ι → ℝ) (c : ℕ → ℝ)
    (hw : ∀ n i, i ∈ s n → 0 ≤ w n i)
    (hu : TendstoUniformlyOn (fun n t => c n + ∑ i ∈ s n, w n i * t i) f atTop C) :
    ∃ x ∈ M.independent, IsMaxOn f C x := by
  apply optimize h hc hn
  · exact hu.continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
      (continuous_const.add (continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i))).continuousOn))
  intro x hx y hy z hz p q hp hq hpq hd
  apply le_of_tendsto_of_tendsto' (hu.tendsto_at hx)
    (((hu.tendsto_at hy).const_mul p).add ((hu.tendsto_at hz).const_mul q))
  exact fun n => positive_score (s n) (w n) (c n) (hw n) hx hy hz hp hq hpq hd

#print axioms variance
#print axioms universal_iff_unique
#print axioms optimize_limit

end Data
end Theory

section Representation

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Positive normalized expectations on all continuous real functions.
These live in the topology of pointwise convergence. -/
def states (X : Type*) [TopologicalSpace X] : Set (C(X, ℝ) → ℝ) :=
  {L | L 1 = 1 ∧ (∀ f g, L (f + g) = L f + L g) ∧
    (∀ (a : ℝ) f, L (a • f) = a * L f) ∧ ∀ f, 0 ≤ f → 0 ≤ L f}

theorem state_map {L : C(X, ℝ) → ℝ} (h : L ∈ states X) :
    ∃ f : C(X, ℝ) →L[ℝ] ℝ, (⇑f = L) ∧ ∀ g, ‖L g‖ ≤ ‖g‖ := by
  let l : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L, map_add' := h.2.1, map_smul' := h.2.2.1 }
  have bound (g : C(X, ℝ)) : ‖L g‖ ≤ ‖g‖ := by
    have hl : l 1 = 1 := h.1
    have h₁ : 0 ≤ l (‖g‖ • 1 - g) := by
      apply h.2.2.2
      intro x
      have hx : g x ≤ ‖g‖ := (le_abs_self (g x)).trans (g.norm_coe_le_norm x)
      simpa using (sub_nonneg.mpr hx)
    have h₂ : 0 ≤ l (‖g‖ • 1 + g) := by
      apply h.2.2.2
      intro x
      have hx : -g x ≤ ‖g‖ := (neg_le_abs (g x)).trans (g.norm_coe_le_norm x)
      simpa using (neg_le_iff_add_nonneg.mp hx)
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hl, mul_one] at h₁ h₂
    rw [Real.norm_eq_abs, abs_le]
    change -‖g‖ ≤ l g ∧ l g ≤ ‖g‖
    constructor <;> linarith
  exact ⟨l.mkContinuous 1 (by intro g; rw [one_mul]; exact bound g), rfl, bound⟩

theorem compact_states (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    IsCompact (states X) := by
  have hb : IsCompact {L : C(X, ℝ) → ℝ | ∀ f, L f ∈ Icc (-‖f‖) ‖f‖} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine hb.of_isClosed_subset ?_ ?_
  · unfold states
    simp only [setOf_and, setOf_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact isClosed_eq (continuous_apply 1) continuous_const
    · refine isClosed_iInter fun f => isClosed_iInter fun g => ?_
      exact isClosed_eq (continuous_apply (f + g)) ((continuous_apply f).add (continuous_apply g))
    · refine isClosed_iInter fun a => isClosed_iInter fun f => ?_
      exact isClosed_eq (continuous_apply (a • f)) (continuous_const.mul (continuous_apply f))
    · refine isClosed_iInter fun f => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const (continuous_apply f)
  · intro L h f
    obtain ⟨_, _, hb'⟩ := state_map h
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hb' f)

theorem convex_states (X : Type*) [TopologicalSpace X] : Convex ℝ (states X) := by
  intro L hL N hN p q hp hq hpq
  refine ⟨?_, ?_, ?_, ?_⟩
  · change p * L 1 + q * N 1 = 1
    rw [hL.1, hN.1, mul_one, mul_one, hpq]
  · intro f g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL.2.1, hN.2.1]
    ring
  · intro a f
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL.2.2.1, hN.2.2.1]
    ring
  · intro f hf
    exact add_nonneg (mul_nonneg hp (hL.2.2.2 f hf)) (mul_nonneg hq (hN.2.2.2 f hf))

/-- Read off a solution rank as a continuous function on the given set. -/
def coord (S : Set (Table ι)) (i : ι) : C(S, ℝ) :=
  ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩

/-- Compactness gives a state representing each point of the closed hull,
using only products of compact real intervals. -/
theorem state_exists {S : Set (Table ι)} (hs : IsCompact S) {x : Table ι}
    (hx : x ∈ closure (convexHull ℝ S)) :
    ∃ L ∈ states S, ∀ i, L (coord S i) = x i := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let b : (C(S, ℝ) → ℝ) →ₗ[ℝ] Table ι :=
    { toFun := fun L i => L (coord S i), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  have hc : Continuous b := continuous_pi fun i => continuous_apply (coord S i)
  have he : S ⊆ b '' states S := by
    intro y hy
    let z : S := ⟨y, hy⟩
    exact ⟨fun f => f z, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ hf => hf z⟩, rfl⟩
  obtain ⟨L, hL, e⟩ := closure_minimal
    (convexHull_min he ((convex_states S).linear_image b))
    ((compact_states S).image hc).isClosed hx
  exact ⟨L, hL, congrFun e⟩

end Representation

#print axioms state_exists

/-- A multiplication-closed family of rank coordinates determines the
expectations of every continuous function. -/
theorem state_unique {S : Set (Table ι)} (hs : IsCompact S)
    (hmul : ∀ i j, ∃ k l, coord S i * coord S j = coord S k - coord S l)
    {L N : C(S, ℝ) → ℝ} (hL : L ∈ states S) (hN : N ∈ states S)
    (he : ∀ i, L (coord S i) = N (coord S i)) : L = N := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs
  obtain ⟨l, rfl, _⟩ := state_map hL
  obtain ⟨n, rfl, _⟩ := state_map hN
  let G : Set C(S, ℝ) := insert 1 (range (coord S))
  let V := Submodule.span ℝ G
  have h1 : (1 : C(S, ℝ)) ∈ V := Submodule.subset_span (mem_insert 1 _)
  have hv (i : ι) : coord S i ∈ V :=
    Submodule.subset_span (mem_insert_of_mem 1 (mem_range_self i))
  have hp (f g : C(S, ℝ)) (hf : f ∈ G) (hg : g ∈ G) : f * g ∈ V := by
    rcases hf with rfl | ⟨i, rfl⟩
    · rw [one_mul]
      exact Submodule.subset_span hg
    rcases hg with rfl | ⟨j, rfl⟩
    · rw [mul_one]
      exact hv i
    obtain ⟨k, m, eq⟩ := hmul i j
    rw [eq]
    exact V.sub_mem (hv k) (hv m)
  have hleft (f : C(S, ℝ)) (hf : f ∈ G) (g : C(S, ℝ)) (hg : g ∈ V) : f * g ∈ V := by
    induction hg using Submodule.span_induction with
    | mem g h => exact hp f g hf h
    | zero => rw [mul_zero]; exact V.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact V.smul_mem a hx
  have hm (f g : C(S, ℝ)) (hf : f ∈ V) (hg : g ∈ V) : f * g ∈ V := by
    induction hf using Submodule.span_induction with
    | mem f h => exact hleft f h g hg
    | zero => rw [zero_mul]; exact V.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact V.add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact V.smul_mem a hx
  let A := V.toSubalgebra h1 hm
  have sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h => hxy (Subtype.ext h) : x.val ≠ y.val)
    exact ⟨_, ⟨coord S i, hv i, rfl⟩, hi⟩
  have agree : (A : Set C(S, ℝ)) ⊆ {f | l f = n f} := by
    intro f hf
    change f ∈ V at hf
    change l f = n f
    induction hf using Submodule.span_induction with
    | mem f h =>
      rcases h with rfl | ⟨i, rfl⟩
      · exact hL.1.trans hN.1.symm
      · exact he i
    | zero => rw [map_zero, map_zero]
    | add f g _ _ hf hg => rw [map_add, map_add, hf, hg]
    | smul a f _ hf => rw [map_smul, map_smul, hf]
  funext f
  exact closure_minimal agree (isClosed_eq l.continuous n.continuous)
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A sep f)

#print axioms state_unique

namespace Data
variable {B O : Type*} {M : Data C B O}

/-- Theorem C at the level of positive functionals on the continuous
functions. A box of two solution tests is itself a term, so specify its
two ranks as in (1). No measure representation theorem is invoked. -/
theorem unique_state (h : M.Conditions) (hc : IsCompact C) (hv : Convex ℝ C)
    (hbox : ∀ i j, ∃ k l, ∀ t ∈ C, M.box (M.copy i) (M.sol j) t = t k - t l)
    {x : Table ι} (hx : x ∈ M.face) :
    ∃! L, L ∈ states M.independent ∧ ∀ i, L (coord M.independent i) = x i := by
  rw [← closed_hull h hc hv] at hx
  have hi := M.compact_independent hc
  obtain ⟨L, hL, he⟩ := state_exists hi hx
  refine ⟨L, ⟨hL, he⟩, fun N hN =>
    state_unique hi ?_ hN.1 hL (fun i => (hN.2 i).trans (he i).symm)⟩
  intro i j
  obtain ⟨k, l, e⟩ := hbox i j
  refine ⟨k, l, ?_⟩
  ext t
  change t.val i * t.val j = t.val k - t.val l
  rw [← e t.val t.property.1, t.property.2, M.relocate _ t.property.1, M.solution _ t.property.1]

#print axioms unique_state

/-! ## Producing the numerical conditioning interface from submodule data -/

/-- A witness for (3) consists of actual subspaces and distinguished ranks. -/
inductive TestWitness (a s t r q box : ℝ) : Prop
  | diagram {K X X' : Type*} [Field K] [AddCommGroup X] [Module K X]
      [AddCommGroup X'] [Module K X']
      {u : X →ₗ[K] X'} {D : Submodule K X} {H : Submodule K X'}
      {d : Submodule K X → ℝ} {d' : Submodule K X' → ℝ}
      (hD : RankedProjection u D H d d' a s t r q)
      (hb : box = d (D ⊓ LinearMap.ker u))

/-- An output has a presentation by a homogeneous system and its
augmentation. The right-hand side rank is the restricted output rank. -/
inductive OutputWitness (a s : ℝ) (t r q : Table ι) (box out : ℝ) : Prop
  | diagram {K X Y X' Y' : Type*} [Field K] [AddCommGroup X] [Module K X]
      [AddCommGroup Y] [Module K Y] [AddCommGroup X'] [Module K X']
      [AddCommGroup Y'] [Module K Y']
      {u : X →ₗ[K] X'} {D : Submodule K X} {H : Submodule K X'}
      {d : Submodule K X → ℝ} {d' : Submodule K X' → ℝ}
      (π : X →ₗ[K] Y) (π' : X' →ₗ[K] Y') (v : Y →ₗ[K] Y')
      (comm : ∀ x, π' (u x) = v (π x)) (i j : ι)
      (hD : RankedProjection u D H d d' a s (t i) (r i) (q i))
      (hE : RankedProjection u (D ⊓ LinearMap.ker π) (H ⊓ LinearMap.ker π')
        d d' a s (t j) (r j) (q j))
      (rank : Submodule K Y → ℝ)
      (hπ : rank ((D ⊓ LinearMap.ker u).map π) =
        d (D ⊓ LinearMap.ker u) - d ((D ⊓ LinearMap.ker u) ⊓ LinearMap.ker π))
      (hbox : box = rank (D.map π ⊓ LinearMap.ker v))
      (hout : out = r i - r j)

theorem TestWitness.ranks {a s t r q box : ℝ} (h : TestWitness a s t r q box) :
    a * t ≤ s * r + (a-s) * q ∧ box = s * r := by
  cases h with
  | diagram hD hb => exact ⟨hD.defect.2.1, hb.trans hD.restriction⟩

theorem OutputWitness.lift {a s : ℝ} {t r q : Table ι} {box out : ℝ}
    (h : OutputWitness a s t r q box out)
    (h0 : ∀ i, a * t i = s * r i + (a-s) * q i) : box = s * out := by
  cases h with
  | diagram π π' v comm i j hD hE rank hπ hbox hout =>
    have hlift := hE.defect.2.2.mp (h0 j)
    rw [hbox, lift_output π π' v comm hD.included hlift, hπ, inf_right_comm,
      hD.restriction, hE.restriction, hout, mul_sub]

/-- The image condition is rank subtraction for the quotient of vC,
using the fixed column masses. No lifting or independence is required. -/
structure Diagrams (M : Data C B O) (t : Table ι) (b : B) (r q : Table ι) : Prop where
  restrict_mem : r ∈ C
  quotient_mem : q ∈ C
  solutions : ∀ i, TestWitness (M.arity b) (M.mass b t) (t i) (r i) (q i) (M.box b (M.sol i) t)
  images : ∀ i, (M.arity b - M.mass b t) * M.term (M.image i) q =
    M.arity b * M.term (M.image i) t - M.box b (M.image i) t
  outputs : ∀ o, OutputWitness (M.arity b) (M.mass b t) t r q (M.box b o t) (M.term o r)

theorem Diagrams.split {t r q : Table ι} {b : B} (h : M.Diagrams t b r q)
    (ht : t ∈ C) (hs : 0 < M.mass b t) (ha : M.mass b t < M.arity b) : M.Split t b r q := by
  have hr i := (h.solutions i).ranks.2
  have eq i : M.gap b i t =
      M.mass b t * r i + (M.arity b - M.mass b t) * q i - M.arity b * t i := by
    have he := h.images i
    have hc := M.column_sum t ht i
    have hc' := M.column_sum q h.quotient_mem i
    rw [M.solution _ ht] at hc
    rw [M.solution _ h.quotient_mem] at hc'
    rw [gap, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hr]
    rw [show M.term (M.image i) t = M.cost i - t i by linarith,
        show M.term (M.image i) q = M.cost i - q i by linarith] at he
    linarith
  refine ⟨h.restrict_mem, h.quotient_mem, hs.le, ha.le,
    fun i => (eq i).symm ▸ sub_nonneg.mpr (h.solutions i).ranks.1, eq, hr, ?_,
    fun e => (ha.ne e).elim, fun e => (hs.ne' e).elim⟩
  intro h0 o
  exact (h.outputs o).lift fun i => (sub_eq_zero.mp ((eq i).symm.trans (h0 i))).symm

/-- The trivial endpoint construction. -/
theorem split_endpoint {t : Table ι} {b : B} (ht : t ∈ C)
    (hl : 0 ≤ M.mass b t) (hu : M.mass b t ≤ M.arity b)
    (he : ∀ o, M.box b o t = M.mass b t * M.term o t) : M.Split t b t t := by
  have h0 i : M.gap b i t = 0 := by
    simp only [gap, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, he, ← mul_add, M.column_sum t ht]
    ring
  refine ⟨ht, ht, hl, hu, fun i => (h0 i).ge, ?_, ?_, fun _ => he, fun _ => rfl, fun _ => rfl⟩
  · intro i
    rw [h0]
    ring
  · intro i
    rw [he, M.solution t ht]

/-- Realization assumptions needed by the selection, optimization and face
theorems. The endpoint identities concern only zero and full blocks. -/
structure Realizations (M : Data C B O) : Prop where
  bounds : ∀ t ∈ C, ∀ b, 0 ≤ M.mass b t ∧ M.mass b t ≤ M.arity b
  endpoints : ∀ t ∈ C, ∀ b, (M.mass b t = 0 ∨ M.mass b t = M.arity b) →
    ∀ o, M.box b o t = M.mass b t * M.term o t
  diagrams : ∀ t ∈ C, ∀ b, 0 < M.mass b t → M.mass b t < M.arity b →
    ∃ r q, M.Diagrams t b r q

theorem Realizations.conditions (h : M.Realizations) : M.Conditions := by
  intro t ht b
  obtain ⟨hl, hu⟩ := h.bounds t ht b
  rcases hl.eq_or_lt with e | hpos
  · exact ⟨t, t, split_endpoint ht hl hu (h.endpoints t ht b (.inl e.symm))⟩
  rcases hu.eq_or_lt with e | hlt
  · exact ⟨t, t, split_endpoint ht hl hu (h.endpoints t ht b (.inr e))⟩
  obtain ⟨r, q, hr⟩ := h.diagrams t ht b hpos hlt
  exact ⟨r, q, hr.split ht hpos hlt⟩

/-- Simultaneous matrix factorization given the compact class and its
conditional submodule presentations. -/
theorem Realizations.selection (h : M.Realizations) (hc : IsCompact C) (hn : C.Nonempty) :
    ∃ t ∈ C, ∀ b o, M.box b o t = M.mass b t * M.term o t :=
  exists_independent h.conditions hc hn

#print axioms Diagrams.split
#print axioms Realizations.selection
end Data

open MeasureTheory

section Borel
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- Integration against a probability measure gives a state. -/
theorem integral_state (μ : Measure X) [IsProbabilityMeasure μ] :
    (fun f : C(X, ℝ) => ∫ x, f x ∂μ) ∈ states X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · intro f g
    exact integral_add (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  · intro c f
    exact integral_const_mul c f
  · intro f hf
    exact integral_nonneg hf

variable [T2Space X]

private theorem le_measure_open {μ ν : Measure X} [μ.Regular] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ f : C(X, ℝ), (∫ x, f x ∂μ) = ∫ x, f x ∂ν)
    {U : Set X} (hu : IsOpen U) : μ U ≤ ν U := by
  rw [hu.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hku => iSup_le fun hk => ?_
  obtain ⟨f, he, hf, hb⟩ := exists_continuous_zero_one_of_isClosed
    hu.isClosed_compl hk.isClosed (disjoint_compl_left.mono_right hku)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν U),
    ← measureReal_def, ← measureReal_def, ← integral_indicator_one hk.isClosed.measurableSet,
    ← integral_indicator_one hu.measurableSet]
  have hs := HasCompactSupport.of_compactSpace (⇑f)
  refine le_trans (b := ∫ x, f x ∂μ) ?_ ?_
  · apply integral_mono ((integrable_const _).indicator hk.isClosed.measurableSet)
      (f.continuous.integrable_of_hasCompactSupport hs)
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, hf hx]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact (hb x).1
  · rw [h]
    apply integral_mono (f.continuous.integrable_of_hasCompactSupport hs)
      ((integrable_const _).indicator hu.measurableSet)
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hb x).2
    · rw [indicator_of_notMem hx, he hx]
      exact le_rfl

/-- Regularity upgrades uniqueness on test functions to measure equality
without any countability restriction on the index set. -/
theorem regular_ext {μ ν : Measure X} [μ.Regular] [ν.Regular]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : C(X, ℝ), (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν :=
  Measure.OuterRegular.ext_isOpen fun _ hu =>
    le_antisymm (le_measure_open h hu) (le_measure_open (fun f => (h f).symm) hu)

end Borel

/-- Any two regular Borel probabilities representing the same face point
are equal. The existence result below uses the corresponding unique
positive normalized functional and a compact representation argument. -/
theorem Data.measure_unique {B O : Type*} {M : Data C B O}
    [MeasurableSpace M.independent] [BorelSpace M.independent]
    (h : M.Conditions) (hc : IsCompact C) (hv : Convex ℝ C)
    (hbox : ∀ i j, ∃ k l, ∀ t ∈ C, M.box (M.copy i) (M.sol j) t = t k - t l)
    {x : Table ι} (hx : x ∈ M.face)
    {μ ν : Measure M.independent} [μ.Regular] [ν.Regular]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ i, (∫ t, t.val i ∂μ) = x i)
    (hν : ∀ i, (∫ t, t.val i ∂ν) = x i) : μ = ν := by
  letI : CompactSpace M.independent := isCompact_iff_compactSpace.mp (M.compact_independent hc)
  have he := (Data.unique_state h hc hv hbox hx).unique
    ⟨integral_state μ, hμ⟩ ⟨integral_state ν, hν⟩
  exact regular_ext (congrFun he)

#print axioms Data.measure_unique

/-! ## Representing a state by a regular probability

For compact spaces we can avoid a general representation theorem. Assign a
compact set the infimum of the expectations of its continuous majorants.
The induced regular measure dominates that content on compact sets. Slicing
a function in steps of ε then compares its integral and expectation.
-/

namespace Representation
open TopologicalSpace
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (L : C(X, ℝ) →L[ℝ] ℝ)

private def covers (K : Compacts X) : Set ℝ :=
  L '' {f | 0 ≤ f ∧ ∀ x ∈ K, 1 ≤ f x}

private def weight (K : Compacts X) : ℝ := sInf (covers L K)

omit [CompactSpace X] [T2Space X] in
private theorem lower (K : Compacts X) {a : ℝ}
    (h : ∀ f : C(X, ℝ), 0 ≤ f → (∀ x ∈ K, 1 ≤ f x) → a ≤ L f) : a ≤ weight L K := by
  refine le_csInf ⟨L 1, 1, ⟨fun _ => zero_le_one, fun _ _ => le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨f, ⟨hf, hk⟩, rfl⟩
  exact h f hf hk

variable (pos : Monotone L)

include pos in
omit [CompactSpace X] [T2Space X] in
private theorem upper (K : Compacts X) (f : C(X, ℝ)) (hf : 0 ≤ f)
    (hk : ∀ x ∈ K, 1 ≤ f x) : weight L K ≤ L f := by
  have hb : BddBelow (covers L K) := by
    refine ⟨L 0, ?_⟩
    rintro _ ⟨g, ⟨hg, _⟩, rfl⟩
    exact pos hg
  exact csInf_le hb ⟨f, ⟨hf, hk⟩, rfl⟩

include pos in
omit [CompactSpace X] [T2Space X] in
private theorem weight_nonneg (K : Compacts X) : 0 ≤ weight L K :=
  lower L K fun _ hf _ => (map_zero L).symm.le.trans (pos hf)

include pos in
omit [CompactSpace X] [T2Space X] in
private theorem weight_union (A B : Compacts X) :
    weight L (A ⊔ B) ≤ weight L A + weight L B := by
  rw [← sub_le_iff_le_add]
  apply lower
  intro g hg hB
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  apply lower
  intro f hf hA
  rw [sub_le_iff_le_add, ← map_add]
  apply upper L pos _ _ (add_nonneg hf hg)
  intro x hx
  rcases hx with hx | hx
  · exact le_add_of_nonneg_of_le (hf x) (hB x hx)
  · exact le_add_of_le_of_nonneg (hA x hx) (hg x)

include pos in
private theorem weight_disjoint (A B : Compacts X) (hd : Disjoint (A : Set X) B) :
    weight L A + weight L B ≤ weight L (A ⊔ B) := by
  obtain ⟨g, hA, hB, hg⟩ := exists_continuous_zero_one_of_isClosed
    A.isCompact.isClosed B.isCompact.isClosed hd
  apply lower
  intro f hf hu
  have ha : weight L A ≤ L (f * (1 - g)) := by
    apply upper L pos
    · intro x
      exact mul_nonneg (hf x) (sub_nonneg.mpr (hg x).2)
    · intro x hx
      simpa [hA hx] using (show 1 ≤ f x from hu x (Or.inl hx))
  have hb : weight L B ≤ L (f * g) := by
    apply upper L pos
    · intro x
      exact mul_nonneg (hf x) (hg x).1
    · intro x hx
      simpa [hB hx] using (show 1 ≤ f x from hu x (Or.inr hx))
  apply (add_le_add ha hb).trans_eq
  rw [← map_add, ← mul_add, sub_add_cancel, mul_one]

private def content (pos : Monotone L) : Content X where
  toFun K := ⟨weight L K, weight_nonneg L pos K⟩
  mono' A B h := lower L B fun f hf hk => upper L pos A f hf fun x hx => hk x (h hx)
  sup_disjoint' A B h _ _ :=
    Subtype.ext (le_antisymm (weight_union L pos A B) (weight_disjoint L pos A B h))
  sup_le' := weight_union L pos

variable [MeasurableSpace X] [BorelSpace X]

private def probability (pos : Monotone L) := (content L pos).measure

include pos in
private theorem prob (one : L 1 = 1) : IsProbabilityMeasure (probability L pos) := by
  have h : weight L ⟨univ, isCompact_univ⟩ = 1 := by
    refine le_antisymm ((upper L pos _ 1 (fun _ => zero_le_one) (fun _ _ => le_rfl)).trans_eq one) ?_
    exact lower L _ fun _ _ hk => one.symm.le.trans (pos (fun x => hk x (mem_univ x)))
  constructor
  rw [probability, Content.measure_apply _ MeasurableSet.univ,
    Content.outerMeasure_of_isOpen _ _ isOpen_univ,
    Content.innerContent_of_isCompact _ isCompact_univ isOpen_univ]
  have e : (content L pos).toFun ⟨univ, isCompact_univ⟩ = 1 := Subtype.ext h
  change (↑((content L pos).toFun ⟨univ, isCompact_univ⟩) : ENNReal) = 1
  rw [e, ENNReal.coe_one]

include pos in
private theorem dominates (one : L 1 = 1) (K : Compacts X) :
    weight L K ≤ (probability L pos).real K := by
  letI := prob L pos one
  have h : content L pos K ≤ probability L pos K := by
    rw [probability, Content.measure_apply _ K.isCompact.isClosed.measurableSet]
    exact Content.le_outerMeasure_compacts _ _
  exact ENNReal.toReal_mono (measure_ne_top (probability L pos) _) h


private def tail (ε : ℝ) (f : C(X, ℝ)) : C(X, ℝ) :=
  (f - ε • 1) ⊔ 0

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem tail_apply (ε : ℝ) (f : C(X, ℝ)) (x : X) :
    tail ε f x = max (f x - ε) 0 := by
  change max (f x - ε * 1) 0 = _
  rw [mul_one]

include pos in
private theorem slice (one : L 1 = 1) {ε : ℝ} (he : 0 < ε)
    (n : ℕ) (f : C(X, ℝ)) (hf : 0 ≤ f) (hb : ∀ x, f x ≤ n * ε) :
    L (tail ε f) ≤ ∫ x, f x ∂(probability L pos) := by
  let μ := probability L pos
  letI : IsProbabilityMeasure μ := prob L pos one
  induction n generalizing f with
  | zero =>
    have h0 : tail ε f = 0 := by
      ext x
      rw [tail_apply, max_eq_right]
      · rfl
      · have := hb x
        simp at this
        linarith
    rw [h0, map_zero]
    exact integral_nonneg hf
  | succ n ih =>
    let r := tail ε f
    have er x : r x = max (f x - ε) 0 := tail_apply ε f x
    have hr : 0 ≤ r := fun x => (le_max_right _ _).trans_eq (er x).symm
    have hb' (x : X) : r x ≤ n * ε := by
      rw [er]
      apply max_le
      · have := hb x
        rw [Nat.cast_succ, add_mul, one_mul] at this
        linarith
      · exact mul_nonneg (Nat.cast_nonneg _) he.le
    have hk : IsClosed {x | ε ≤ f x} := isClosed_le continuous_const f.continuous
    let K : Compacts X := ⟨_, hk.isCompact⟩
    have bound : L (r - tail ε r) ≤ ε * μ.real K := by
      rw [mul_comm, ← div_le_iff₀ he]
      apply le_trans _ (dominates L pos one K)
      apply lower
      intro g hg hK
      rw [div_le_iff₀ he, mul_comm, ← smul_eq_mul, ← map_smul]
      apply pos
      intro x
      change r x - tail ε r x ≤ ε * g x
      rw [tail_apply ε r x]
      by_cases h : ε ≤ f x
      · exact (sub_le_comm.mp (le_max_left (r x - ε) 0)).trans
          (le_mul_of_one_le_right he.le (hK x h))
      · have eq : r x = 0 := (er x).trans (max_eq_right (by linarith))
        rw [eq]
        exact (sub_nonpos.mpr (le_max_right _ _)).trans (mul_nonneg he.le (hg x))
    have hint : ε * μ.real K ≤ ∫ x, f x - r x ∂μ := by
      rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const ε (s := (K : Set X)) hk.measurableSet]
      refine integral_mono ((integrable_const ε).indicator hk.measurableSet)
        ((f - r).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
      intro x
      change {x | ε ≤ f x}.indicator (fun _ => ε) x ≤ f x - r x
      rw [er]
      by_cases h : ε ≤ f x
      · rw [indicator_of_mem (show x ∈ {x | ε ≤ f x} from h), max_eq_left (sub_nonneg.mpr h)]
        linarith
      · rw [indicator_of_notMem (show x ∉ {x | ε ≤ f x} from h), max_eq_right (by linarith)]
        simpa using (show (0 : ℝ) ≤ f x from hf x)
    rw [integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (r.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hint
    rw [map_sub] at bound
    change L r ≤ ∫ x, f x ∂μ
    have step : L (tail ε r) ≤ ∫ x, r x ∂μ := ih r hr hb'
    linarith

include pos in
private theorem integral_bound (one : L 1 = 1) (f : C(X, ℝ)) :
    L f ≤ ∫ x, f x ∂(probability L pos) := by
  let μ := probability L pos
  letI : IsProbabilityMeasure μ := prob L pos one
  let g : C(X, ℝ) := f + ‖f‖ • 1
  have hg : 0 ≤ g := by
    intro x
    have hh : -f x ≤ ‖f‖ := (neg_le_abs _).trans (f.norm_coe_le_norm x)
    simpa [g] using (neg_le_iff_add_nonneg'.mp hh)
  have h : L g ≤ ∫ x, g x ∂μ := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨n, hn⟩ := exists_nat_gt (‖g‖ / ε)
    have hstep : L (tail ε g) ≤ ∫ x, g x ∂μ := slice L pos one he n g hg fun x =>
      ((le_abs_self (g x)).trans (g.norm_coe_le_norm x)).trans (div_lt_iff₀ he |>.mp hn).le
    have hm : g ≤ tail ε g + ε • 1 := by
      intro x
      change g x ≤ tail ε g x + ε * 1
      rw [tail_apply, mul_one, ← sub_le_iff_le_add]
      exact le_max_left _ _
    apply (pos hm).trans
    rw [map_add, map_smul, one, smul_eq_mul, mul_one]
    exact add_le_add_left hstep ε
  have he : (∫ x, g x ∂μ) = (∫ x, f x ∂μ) + ‖f‖ := by
    simp only [g, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    rw [integral_add (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
    simp
  rw [he] at h
  change L (f + ‖f‖ • 1) ≤ _ at h
  rw [map_add, map_smul, one, smul_eq_mul, mul_one] at h
  exact le_of_add_le_add_right h

/-- Compact real Riesz representation for states, constructed via contents. -/
theorem represents {F : C(X, ℝ) → ℝ} (hF : F ∈ states X) :
    ∃ μ : Measure X, μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∀ f : C(X, ℝ), (∫ x, f x ∂μ) = F f := by
  obtain ⟨l, rfl, _⟩ := state_map hF
  have hm : Monotone l := by
    intro f g hfg
    apply sub_nonneg.mp
    rw [← map_sub]
    exact hF.2.2.2 _ (sub_nonneg.mpr hfg)
  refine ⟨probability l hm, show (content l hm).measure.Regular from inferInstance,
    prob l hm hF.1, fun f => le_antisymm ?_ (integral_bound l hm hF.1 f)⟩
  have h := integral_bound l hm hF.1 (-f)
  rw [map_neg, show (⇑(-f)) = fun x => -f x from rfl, integral_neg, neg_le_neg_iff] at h
  exact h

end Representation

#print axioms Representation.represents

/-- The regular Borel probability assertion of Theorem C. -/
theorem Data.barycenter {B O : Type*} {M : Data C B O}
    [MeasurableSpace M.independent] [BorelSpace M.independent]
    (h : M.Realizations) (hc : IsCompact C) (hv : Convex ℝ C)
    (hbox : ∀ i j, ∃ k l, ∀ t ∈ C, M.box (M.copy i) (M.sol j) t = t k - t l)
    {x : Table ι} (hx : x ∈ M.face) :
    ∃! μ : Measure M.independent, μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∀ i, (∫ t, t.val i ∂μ) = x i := by
  letI : CompactSpace M.independent := isCompact_iff_compactSpace.mp (M.compact_independent hc)
  obtain ⟨F, ⟨hF, hcoord⟩, _⟩ := Data.unique_state h.conditions hc hv hbox hx
  obtain ⟨μ, hreg, hprob, he⟩ := Representation.represents hF
  have hμ (i : ι) : (∫ t, t.val i ∂μ) = x i :=
    (he (coord M.independent i)).trans (hcoord i)
  refine ⟨μ, ⟨hreg, hprob, hμ⟩, ?_⟩
  rintro ν ⟨hvreg, hvprob, hν⟩
  exact Data.measure_unique h.conditions hc hv hbox hx hν hμ

#print axioms Data.barycenter
end Gaussian.Selection
