module

public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Graviterra · Weighted paths, joint margins and integer delay

Port of the graph margin proofs from the accompanying Lean 4.28.0 archive.
The final public theorem spells out the optimization problem without
using project-specific definitions in its statement.
-/

noncomputable section
namespace Replication
open Finset

/-- Probability vectors as ordinary functions. -/
def probSimplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  { p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 }

theorem convex_prob (I : Type*) [Fintype I] : Convex ℝ (probSimplex I) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hp.2, hq.2, mul_one, hab]

theorem compact_prob (I : Type*) [Fintype I] : IsCompact (probSimplex I) := by
  have closed : IsClosed (probSimplex I) := by
    unfold probSimplex
    rw [Set.ofPred_and, Set.ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : I → ℝ) 1)) closed
  intro p hp
  refine ⟨hp.1, fun i => ?_⟩
  exact (single_le_sum (s := univ) (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2

theorem single_prob {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    Pi.single i 1 ∈ probSimplex I := by
  refine ⟨fun j => ?_, by simp⟩
  rw [Pi.single_apply]
  split <;> simp

end Replication
end

/-!
# Adjacent rays at a finite budget

By adding the endpoint vectors we obtain a new affordable ray or a
certificate that every interior word is too expensive.
-/

noncomputable section

namespace Replication.Shape

/-- Prices are positive and both singleton probes are available. -/
structure Budget where
  u : ℕ
  v : ℕ
  n : ℕ
  hu : 0 < u
  hv : 0 < v
  fu : u ≤ n
  fv : v ≤ n

/-- Adjacent rays at the given budget. -/
structure Cell (t : Budget) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ha : 0 < a
  hd : 0 < d
  det : a * d = b * c + 1
  left : t.u * a + t.v * b ≤ t.n
  right : t.u * c + t.v * d ≤ t.n
  outside : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d)

variable {t : Budget}

def Cell.Contains (s : Cell t) (x y : ℝ) : Prop :=
  s.b * x ≤ s.a * y ∧ s.c * y ≤ s.d * x

private theorem refine_cell {x y : ℝ} (k a b c d : ℕ)
    (ha : 0 < a) (hd : 0 < d) (det : a * d = b * c + 1)
    (left : t.u * a + t.v * b ≤ t.n) (right : t.u * c + t.v * d ≤ t.n)
    (lo : b * x ≤ a * y) (hi : c * y ≤ d * x)
    (hk : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d) + k) :
    ∃ s : Cell t, s.Contains x y := by
  induction k generalizing a b c d with
  | zero => exact ⟨⟨a,b,c,d,ha,hd,det,left,right,by omega⟩, lo, hi⟩
  | succ k ih =>
    by_cases done : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d)
    · exact ⟨⟨a,b,c,d,ha,hd,det,left,right,done⟩, lo, hi⟩
    have mid : t.u * (a+c) + t.v * (b+d) ≤ t.n := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rcases le_total (((b+d : ℕ) : ℝ) * x) (((a+c : ℕ) : ℝ) * y) with h|h
    · refine ih (a+c) (b+d) c d (by omega) hd ?_ mid right h hi ?_
      · rw [Nat.add_mul, Nat.add_mul, det, Nat.mul_comm d]
        omega
      · have hpos := Nat.mul_pos t.hv hd
        rw [Nat.mul_add, Nat.mul_add]
        omega
    · refine ih a b (a+c) (b+d) ha (by omega) ?_ left mid lo h ?_
      · rw [Nat.mul_add, Nat.mul_add, det, Nat.mul_comm a b]
        omega
      · have hpos := Nat.mul_pos t.hu ha
        rw [Nat.mul_add, Nat.mul_add]
        omega

/-- The cells cover every nonnegative real direction, including their boundaries. -/
theorem cover (t : Budget) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ s : Cell t, s.Contains x y := by
  apply refine_cell (x := x) (y := y) (t.n+1) 1 0 0 1 (by decide) (by decide)
    (by decide) (by simpa using t.fu) (by simpa using t.fv)
  · simpa using hy
  · simpa using hx
  · omega

/-- Every strict interior word costs at least the sum of the two endpoint costs. -/
theorem Cell.excludes (s : Cell t) (m n : ℕ) (hm : t.u * m + t.v * n ≤ t.n) :
    s.a * n ≤ s.b * m ∨ s.d * m ≤ s.c * n := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  have mx : s.a + s.c ≤ m := by
    have h₃ := Nat.mul_le_mul_left s.a (Nat.succ_le_of_lt h₂)
    have h₄ := Nat.mul_le_mul_left s.c (Nat.succ_le_of_lt h₁)
    have h₅ := congrArg (fun u => u * m) s.det
    nlinarith only [h₃, h₄, h₅]
  have ny : s.b + s.d ≤ n := by
    have h₃ := Nat.mul_le_mul_left s.b (Nat.succ_le_of_lt h₂)
    have h₄ := Nat.mul_le_mul_left s.d (Nat.succ_le_of_lt h₁)
    have h₅ := congrArg (fun u => u * n) s.det
    nlinarith only [h₃, h₄, h₅]
  have h₆ := Nat.mul_le_mul_left t.u mx
  have h₇ := Nat.mul_le_mul_left t.v ny
  rw [Nat.mul_add] at h₆ h₇
  have := s.outside
  omega

end Replication.Shape
end

/-!
# Integer solutions of the graph margin equations

Opposite losses form unimodular pairs. Each genuine two-way interaction
takes more than half of both row budgets. Eliminating this matching
leaves integer linear combinations, even when the original losses are fractional.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

/-- The loss on the first vertex is a/b and that on the second is c/d. -/
def Cell (l k : ℝ) : Prop :=
  ∃ a b c d : ℕ, 0 < b ∧ 0 < d ∧ b*d = a*c+1 ∧ l*b = a ∧ k*d = c

theorem Cell.swap {l k : ℝ} (h : Cell l k) : Cell k l := by
  obtain ⟨a,b,c,d,hb,hd,he,hl,hk⟩ := h
  exact ⟨c,d,a,b,hd,hb,by rw [mul_comm, he, mul_comm a],hk,hl⟩

theorem Cell.nn {l k : ℝ} (h : Cell l k) : 0 ≤ l := by
  obtain ⟨a,b,c,d,hb,_,_,hl,_⟩ := h
  exact nonneg_of_mul_nonneg_left (by rw [hl]; positivity) (by exact_mod_cast hb)

theorem Cell.whole {l : ℝ} (h : Cell l 0) : ∃ n : ℕ, l = n := by
  obtain ⟨a,b,c,d,_,_,he,hl,hk⟩ := h
  have hc : c = 0 := by simpa using hk.symm
  have hb : b = 1 := (show b = 1 ∧ d = 1 by simpa [hc] using he).1
  exact ⟨a, by simpa [hb] using hl⟩

theorem Cell.half {l k : ℝ} (h : Cell l k) (hl : 0 < l) (hk : 0 < k) :
    1 ≤ 2*l*k := by
  obtain ⟨a,b,c,d,hb,hd,he,ea,ec⟩ := h
  have hbd : 0 < (b:ℝ)*d := by positivity
  have ha : 0 < (a:ℝ) := by rw [← ea]; positivity
  have hc : 0 < (c:ℝ) := by rw [← ec]; positivity
  have hac : 1 ≤ (a:ℝ)*c := by
    have u : 0 < a := by exact_mod_cast ha
    have v : 0 < c := by exact_mod_cast hc
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos u v).ne'
  have e : (b:ℝ)*d = a*(c:ℝ)+1 := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ hbd
  calc
    _ = (a:ℝ)*c+1 := by rw [one_mul, e]
    _ ≤ 2*(a:ℝ)*c := by linarith
    _ = _ := by rw [← ea, ← ec]; ring

/-- The first row of the inverse has natural number entries. -/
theorem Cell.inverse {l k : ℝ} (h : Cell l k) :
    ∃ p q : ℕ, 0 < p ∧ ∀ x y : ℝ, x = p*(x-l*y) + q*(y-k*x) := by
  obtain ⟨a,b,c,d,hb,hd,he,ea,ec⟩ := h
  refine ⟨b*d,a*d,Nat.mul_pos hb hd,fun x y => ?_⟩
  have e : (b:ℝ)*d = a*(c:ℝ)+1 := by exact_mod_cast he
  push_cast
  linear_combination -x*e + (d:ℝ)*y*ea + (a:ℝ)*x*ec

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {x : I → ℝ}

def step (L : I → I → ℝ) (x : I → ℝ) (i : I) := 1 + ∑ j, L i j * x j

def Mixed (L : I → I → ℝ) (i j : I) := 0 < L i j ∧ 0 < L j i

lemma step_mono (h : ∀ i j, Cell (L i j) (L j i)) : Monotone (step L) := by
  intro a b hab i
  exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hab j) (h i j).nn)

lemma fixed_below (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x) (hs : step L x ≤ x) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ step L y = y := by
  let : Fact (0 ≤ x) := ⟨hx⟩
  let F : Set.Icc (0 : I → ℝ) x →o Set.Icc (0 : I → ℝ) x :=
    { toFun := fun z => ⟨step L z, fun i => add_nonneg zero_le_one
        (sum_nonneg fun j _ => mul_nonneg (h i j).nn (z.2.1 j)),
        (step_mono h z.2.2).trans hs⟩
      monotone' := fun _ _ hab => step_mono h hab }
  exact ⟨F.lfp, F.lfp.2.1, F.lfp.2.2, congrArg Subtype.val F.map_lfp⟩

lemma mixed_large (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x ≤ x) {i j : I} (hm : Mixed L i j) : x i < 2 * (L i j * x j) := by
  have hj := single_le_sum (s := univ) (f := fun k => L j k * x k)
    (fun k _ => mul_nonneg (h j k).nn (hx k)) (mem_univ i)
  have hj' : L j i * x i < x j := by linarith [show 1 + ∑ k, L j k * x k ≤ x j from hs j]
  have hhalf := (h i j).half hm.1 hm.2
  linarith [mul_le_mul_of_nonneg_right hhalf (hx i), mul_lt_mul_of_pos_left hj' hm.1]

/-- Two-way edges form a matching. -/
theorem matching (h : ∀ i j, Cell (L i j) (L j i)) (hx : 0 ≤ x)
    (hs : step L x ≤ x) {i j k : I} (hj : Mixed L i j) (hk : Mixed L i k) : j = k := by
  classical
  by_contra bad
  have z := sum_le_sum_of_subset_of_nonneg (f := fun r => L i r * x r)
    (subset_univ ({j,k} : Finset I)) (fun r _ _ => mul_nonneg (h i r).nn (hx r))
  rw [sum_pair bad] at z
  linarith [mixed_large h hx hs hj, mixed_large h hx hs hk,
    show 1 + ∑ r, L i r * x r ≤ x i from hs i]

end Replication.GraphMargin
end

/-!
# From short-word obstructions to finitely many pairs of losses

The two probes corresponding to an edge admit an open interval of winning
ratios. It lies in one of the cells of the two-probe budget. Enlarging
the interval to this cell preserves every prohibited word.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

def budget (q : ℕ) : Shape.Budget := ⟨1,1,q+1,one_pos,one_pos,by omega,by omega⟩

def Blocks (q : ℕ) (l k : ℝ) : Prop :=
  ∀ m n : ℕ, m+n ≤ q+1 → (m:ℝ) ≤ l*n ∨ (n:ℝ) ≤ k*m

/-- Ordered as (count on the second vertex, count on the first). -/
def Pattern (q : ℕ) (l k : ℝ) : Prop :=
  ∃ s : Shape.Cell (budget q), l*s.a = s.b ∧ k*s.d = s.c

theorem Pattern.cell {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Cell l k := by
  obtain ⟨s,hl,hk⟩ := h
  exact ⟨s.b,s.a,s.c,s.d,s.ha,s.hd,s.det,hl,hk⟩

theorem Pattern.swap {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Pattern q k l := by
  obtain ⟨s,hl,hk⟩ := h
  have le := s.left
  have ri := s.right
  have out := s.outside
  simp only [budget, one_mul] at le ri out
  exact ⟨⟨s.d,s.c,s.b,s.a,s.hd,s.ha,by rw [mul_comm, s.det, mul_comm s.b],
    by simp only [budget, one_mul]; omega, by simp only [budget, one_mul]; omega,
    by simp only [budget, one_mul]; omega⟩,hk,hl⟩

theorem Pattern.blocks {q : ℕ} {l k : ℝ} (h : Pattern q l k) : Blocks q l k := by
  obtain ⟨s,hl,hk⟩ := h
  intro m n hm
  rcases s.excludes n m (by simpa [budget,add_comm] using hm) with e|e
  · left
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.a by exact_mod_cast s.ha)
    have z : (s.a:ℝ)*m ≤ (s.b:ℝ)*n := by exact_mod_cast e
    rw [← hl] at z
    linarith
  · right
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.d by exact_mod_cast s.hd)
    have z : (s.d:ℝ)*n ≤ (s.c:ℝ)*m := by exact_mod_cast e
    rw [← hk] at z
    linarith

theorem pure (q : ℕ) : Pattern q q 0 := by
  refine ⟨⟨1,q,0,1,by decide,by decide,by simp,?_,?_,?_⟩,by simp,by simp⟩ <;>
    simp only [budget, one_mul] <;> omega

theorem refine_pair {q : ℕ} {l k x y : ℝ} (hb : Blocks q l k)
    (hx : 0 < x) (hy : 0 < y) (hl : l*y < x) (hk : k*x < y) :
    ∃ u v, Pattern q u v ∧ u ≤ l ∧ v ≤ k := by
  obtain ⟨s,h₁,h₂⟩ := Shape.cover (budget q) hy.le hx.le
  have ha : (0:ℝ) < s.a := by exact_mod_cast s.ha
  have hd : (0:ℝ) < s.d := by exact_mod_cast s.hd
  refine ⟨(s.b:ℝ)/s.a,(s.c:ℝ)/s.d,
    ⟨s,div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hd.ne'⟩, (div_le_iff₀ ha).mpr ?_,
    (div_le_iff₀ hd).mpr ?_⟩
  · rcases hb s.b s.a (by simpa [budget,add_comm] using s.left) with w|w
    · exact w
    · have pb : 0 < (s.b:ℝ) := by
        by_contra! n
        have z := le_antisymm n (Nat.cast_nonneg _)
        rw [z, mul_zero] at w
        exact ha.not_ge w
      linarith [mul_le_mul_of_nonneg_right w hx.le, mul_lt_mul_of_pos_right hk pb]
  · rcases hb s.d s.c (by simpa [budget,add_comm] using s.right) with w|w
    · have pc : 0 < (s.c:ℝ) := by
        by_contra! n
        have z := le_antisymm n (Nat.cast_nonneg _)
        rw [z, mul_zero] at w
        exact hd.not_ge w
      linarith [mul_le_mul_of_nonneg_right w hy.le, mul_lt_mul_of_pos_right hl pc]
    · exact w

variable {I : Type*} [Fintype I]

/-- q + 1 is the maximum prohibited length. Zero encodes a nonedge. -/
structure Graph (I : Type*) where
  q : I → I → ℕ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0

def Form (G : Graph I) (L : I → I → ℝ) : Prop :=
  (∀ i, L i i = 0) ∧ ∀ i j, Pattern (G.q i j) (L i j) (L j i)

theorem refine_table (G : Graph I) (U : I → I → ℝ) (x : I → ℝ)
    (hn : ∀ i j, 0 ≤ U i j) (hs : step U x ≤ x) (hx : 0 ≤ x)
    (hb : ∀ i j, i ≠ j → Blocks (G.q i j) (U i j) (U j i)) :
    ∃ L, Form G L ∧ step L x ≤ x := by
  have strict (i j : I) : U i j * x j < x i := by
    have e := single_le_sum (s := univ) (f := fun r => U i r * x r)
      (fun r _ => mul_nonneg (hn i r) (hx r)) (mem_univ j)
    linarith [show 1 + ∑ r, U i r * x r ≤ x i from hs i]
  have hp (i : I) : 0 < x i := lt_of_le_of_lt (mul_nonneg (hn i i) (hx i)) (strict i i)
  have get (i j : I) :
      ∃ u v, Pattern (G.q i j) u v ∧ u ≤ U i j ∧ v ≤ U j i := by
    by_cases he : i = j
    · subst j
      exact ⟨0,0,by simpa [G.diag] using pure 0, hn i i,hn i i⟩
    exact refine_pair (hb i j he) (hp i) (hp j) (strict i j) (strict j i)
  choose u v hv using get
  let f := Fintype.equivFin I
  let L := fun i j => if f i < f j then u i j else if f j < f i then v j i else 0
  have diag (i) : L i i = 0 := by simp [L]
  have forward (i j : I) (e : f i < f j) : Pattern (G.q i j) (L i j) (L j i) := by
    simpa [L,e,not_lt.mpr e.le] using (hv i j).1
  refine ⟨L,⟨diag, ?_⟩, ?_⟩
  · intro i j
    rcases lt_trichotomy (f i) (f j) with a|a|a
    · exact forward i j a
    · have z := f.injective a
      subst j
      simpa [G.diag,diag] using pure 0
    · rw [G.symm]
      exact (forward j i a).swap
  · intro i
    refine le_trans (add_le_add le_rfl (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (show L i j ≤ U i j from ?_) (hx j))) (hs i)
    unfold L
    split
    · exact (hv i j).2.1
    split
    · exact (hv j i).2.2
    · exact hn i j

end Replication.GraphMargin
end

/-!
# Splitting a two-way edge

Each mixed block dominates a weighted average of its two pure orientations.
The weights depend only on the cell, even for unequal vertex inputs.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

private theorem price_one {D p r l k x y Q : ℝ}
    (hl : 0 < l) (hk : 0 < k) (hy : 0 ≤ y) (hx : l*y ≤ x)
    (hD : 0 < D) (he : D - D*l*k = 1) (hp : p = D*l) (hp' : 1 ≤ p)
    (hQ : 0 ≤ Q) (hq : Q ≤ p+r) :
    y - k*x ≤ x ∧ p*Q*(y-k*x) ≤ (p+r)*l*y := by
  have b : D*(y-k*x) ≤ y := by
    have a := mul_le_mul_of_nonneg_left hx (mul_pos hD hk).le
    have z : (D-D*l*k)*y = 1*y := by rw [he]
    linarith
  constructor
  · apply le_of_mul_le_mul_left _ hD
    calc
      _ ≤ y := b
      _ ≤ p*y := le_mul_of_one_le_left hy hp'
      _ = D*(l*y) := by rw [hp, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hD.le
  · calc
      _ = Q*l*(D*(y-k*x)) := by rw [hp]; ring
      _ ≤ Q*l*y := mul_le_mul_of_nonneg_left b (mul_nonneg hQ hl.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hl.le) hy

theorem prices {a : ℕ} {l k x y : ℝ} (h : Pattern a l k) (hl : 0 < l) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : l*y ≤ x) (h₂ : k*x ≤ y) :
    ∃ p r : ℝ, 0 < p ∧ 0 < r ∧
      (y-k*x ≤ x ∧ p*a*(y-k*x) ≤ (p+r)*l*y) ∧
      (x-l*y ≤ y ∧ r*a*(x-l*y) ≤ (r+p)*k*x) := by
  obtain ⟨s,el,ek⟩ := h
  have ha := s.ha
  have hd := s.hd
  have hb : 0 < s.b := by
    have w : 0 < (s.b:ℝ) := by rw [← el]; positivity
    exact_mod_cast w
  have hc : 0 < s.c := by
    have w : 0 < (s.c:ℝ) := by rw [← ek]; positivity
    exact_mod_cast w
  let D : ℝ := s.a*s.d
  let p : ℝ := s.b*s.d
  let r : ℝ := s.c*s.a
  have hp : 1 ≤ p := by unfold p; exact_mod_cast (show 1 ≤ s.b*s.d from Nat.mul_pos hb hd)
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ s.c*s.a from Nat.mul_pos hc ha)
  have ep : p = D*l := by unfold p D; rw [← el]; ring
  have er : r = D*k := by unfold r D; rw [← ek]; ring
  have det : (s.a:ℝ)*s.d = (s.b:ℝ)*s.c + 1 := by exact_mod_cast s.det
  have he : D-D*l*k = 1 := by
    rw [← el, ← ek] at det
    unfold D
    linarith
  have q : a ≤ s.b*s.d + s.c*s.a := by
    have outside := s.outside
    simp only [budget, one_mul] at outside
    have bd : s.b + s.d ≤ s.b*s.d + 1 := by nlinarith
    have ca : s.c + s.a ≤ s.c*s.a + 1 := by nlinarith
    omega
  have hq : (a:ℝ) ≤ p+r := by unfold p r; exact_mod_cast q
  have hD : 0 < D := by unfold D; positivity
  refine ⟨p,r,zero_lt_one.trans_le hp,zero_lt_one.trans_le hr,?_,?_⟩
  · exact price_one hl hk hy h₁ hD he ep hp (Nat.cast_nonneg _) hq
  · exact price_one hk hl hx h₂ hD (by linarith) er hr (Nat.cast_nonneg _) (by linarith)

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {G : Graph I} {x : I → ℝ}

lemma row_strict (h : Form G L) (hx : 0 ≤ x) (he : step L x = x)
    (i j : I) : L i j * x j < x i := by
  have z := single_le_sum (s := univ) (f := fun r => L i r * x r)
    (fun r _ => mul_nonneg (h.2 i r).cell.nn (hx r)) (mem_univ j)
  linarith [show 1 + ∑ r, L i r * x r = x i from congrFun he i]

omit [Fintype I] in
lemma at_least_one (h : Form G L) {i j : I} (hl : 0 < L i j) (hn : ¬ Mixed L i j) :
    1 ≤ L i j := by
  have z : L j i = 0 := le_antisymm (le_of_not_gt fun w => hn ⟨hl,w⟩) (h.2 j i).cell.nn
  obtain ⟨n,e⟩ := Cell.whole (z ▸ (h.2 i j).cell)
  rw [e] at hl ⊢
  have hn : 0 < n := by exact_mod_cast hl
  exact_mod_cast (show 1 ≤ n from hn)

end Replication.GraphMargin
end

/-!
# Graph equations with distinct positive supplies

The two possible replacements of a mixed edge can have different
positive inhomogeneous terms. A joint invariant bounds the weighted
average of both iterations and yields simultaneous fixed points.
-/

noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I : Type*} [Fintype I] {x d e : I → ℝ} {L A B : I → I → ℝ} {p q : ℝ}

def supply (d : I → ℝ) (L : I → I → ℝ) (x : I → ℝ) (i : I) :=
  d i + ∑ j, L i j * x j

lemma supply_mono (d : I → ℝ) (h : ∀ i j, Cell (L i j) (L j i)) :
    Monotone (supply d L) := by
  intro a b hab i
  exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hab j) (h i j).nn)

lemma supply_below (h : ∀ i j, Cell (L i j) (L j i)) (hd : ∀ i, 0 < d i)
    (hx : 0 ≤ x) (hs : supply d L x ≤ x) :
    ∃ y, 0 ≤ y ∧ y ≤ x ∧ supply d L y = y := by
  let : Fact (0 ≤ x) := ⟨hx⟩
  let F : Set.Icc (0 : I → ℝ) x →o Set.Icc (0 : I → ℝ) x :=
    { toFun := fun z => ⟨supply d L z, fun i => add_nonneg (hd i).le
        (sum_nonneg fun j _ => mul_nonneg (h i j).nn (z.2.1 j)),
        (supply_mono d h z.2.2).trans hs⟩
      monotone' := fun _ _ hab => supply_mono d h hab }
  exact ⟨F.lfp, F.lfp.2.1, F.lfp.2.2, congrArg Subtype.val F.map_lfp⟩

/-- Obtain simultaneous fixed points without a separate spectral estimate. -/
theorem supply_fixed (hA : ∀ i j, Cell (A i j) (A j i))
    (hB : ∀ i j, Cell (B i j) (B j i)) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 ≤ x)
    (P : (I → ℝ) → (I → ℝ) → Prop) (hc : IsClosed {w : (I → ℝ) × (I → ℝ) | P w.1 w.2})
    (h0 : P 0 0)
    (hstep : ∀ y z, 0 ≤ y → 0 ≤ z → P y z →
      (∀ i, p * y i + q * z i ≤ (p+q) * x i) →
      P (supply d A y) (supply e B z) ∧ ∀ i, p * supply d A y i + q * supply e B z i ≤ (p+q) * x i) :
    ∃ y z, 0 ≤ y ∧ 0 ≤ z ∧ supply d A y = y ∧ supply e B z = z ∧ P y z ∧
      ∀ i, p * y i + q * z i ≤ (p+q) * x i := by
  let F := fun w : (I → ℝ) × (I → ℝ) => (supply d A w.1, supply e B w.2)
  have hF : Continuous F := by
    unfold F supply
    fun_prop
  let S := {w : (I → ℝ) × (I → ℝ) | 0 ≤ w ∧ w ≤ F w ∧ P w.1 w.2 ∧
    p • w.1 + q • w.2 ≤ (p+q) • x}
  have hclosed : IsClosed S := by
    have hmix : Continuous (fun w : (I → ℝ) × (I → ℝ) => p • w.1 + q • w.2) := by fun_prop
    exact (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id hF).inter
        (hc.inter (isClosed_le hmix continuous_const)))
  have hcompact : IsCompact S := by
    let upper := ((fun i => (p+q) * x i / p), (fun i => (p+q) * x i / q))
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc (a := 0) (b := upper)) hclosed
    rintro ⟨y,z⟩ ⟨hn,_,_,hb⟩
    have b (i : I) : p * y i + q * z i ≤ (p+q) * x i := hb i
    refine ⟨hn, ?_, ?_⟩
    · intro i
      exact (le_div_iff₀' hp).mpr ((le_add_of_nonneg_right
        (mul_nonneg hq.le (hn.2 i))).trans (b i))
    · intro i
      exact (le_div_iff₀' hq).mpr ((le_add_of_nonneg_left
        (mul_nonneg hp.le (hn.1 i))).trans (b i))
  have hem : S.Nonempty := by
    refine ⟨(0,0), le_rfl, ⟨?_,?_⟩, h0, ?_⟩
    · intro i
      change 0 ≤ supply d A 0 i
      simpa [supply] using (hd i).le
    · intro i
      change 0 ≤ supply e B 0 i
      simpa [supply] using (he i).le
    · intro i
      change p * 0 + q * 0 ≤ (p+q) * x i
      simpa using mul_nonneg (add_pos hp hq).le (hx i)
  let cost := fun w : (I → ℝ) × (I → ℝ) => (∑ i, w.1 i) + ∑ i, w.2 i
  have hcost : Continuous cost := by
    unfold cost
    fun_prop
  obtain ⟨⟨y,z⟩, ⟨hn,hm,hP,hb⟩, hmax⟩ := hcompact.exists_isMaxOn hem hcost.continuousOn
  obtain ⟨hP',hb'⟩ := hstep y z hn.1 hn.2 hP hb
  have hnext : (supply d A y,supply e B z) ∈ S :=
    ⟨hn.trans hm, ⟨supply_mono d hA hm.1, supply_mono e hB hm.2⟩, hP', hb'⟩
  have hle : (∑ i, supply d A y i) + ∑ i, supply e B z i ≤ (∑ i, y i) + ∑ i, z i := hmax hnext
  have hy (i : I) (_ : i ∈ univ) : y i ≤ supply d A y i := hm.1 i
  have hz (i : I) (_ : i ∈ univ) : z i ≤ supply e B z i := hm.2 i
  have ey := (sum_eq_sum_iff_of_le hy).mp (by linarith [sum_le_sum hy, sum_le_sum hz])
  have ez := (sum_eq_sum_iff_of_le hz).mp (by linarith [sum_le_sum hy, sum_le_sum hz])
  exact ⟨y,z,hn.1,hn.2,funext fun i => (ey i (mem_univ i)).symm,
    funext fun i => (ez i (mem_univ i)).symm,hP,hb⟩

/-- At least one of the two branches costs no more than the starting point. -/
theorem supply_bound (hA : ∀ i j, Cell (A i j) (A j i))
    (hB : ∀ i j, Cell (B i j) (B j i)) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 ≤ x)
    (P : (I → ℝ) → (I → ℝ) → Prop) (hc : IsClosed {w : (I → ℝ) × (I → ℝ) | P w.1 w.2})
    (h0 : P 0 0)
    (hstep : ∀ y z, 0 ≤ y → 0 ≤ z → P y z →
      (∀ i, p * y i + q * z i ≤ (p+q) * x i) →
      P (supply d A y) (supply e B z) ∧ ∀ i, p * supply d A y i + q * supply e B z i ≤ (p+q) * x i) :
    (∃ y, 0 ≤ y ∧ supply d A y = y ∧ ∑ i, y i ≤ ∑ i, x i) ∨
    (∃ z, 0 ≤ z ∧ supply e B z = z ∧ ∑ i, z i ≤ ∑ i, x i) := by
  obtain ⟨y,z,hy,hz,ey,ez,_,hb⟩ := supply_fixed hA hB hd he hp hq hx P hc h0 hstep
  by_cases h : ∑ i, y i ≤ ∑ i, x i
  · exact Or.inl ⟨y,hy,ey,h⟩
  refine Or.inr ⟨z,hz,ez,?_⟩
  by_contra! h'
  have hs := sum_le_sum (s := univ) fun i _ => hb i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  linarith [mul_lt_mul_of_pos_left (lt_of_not_ge h) hp, mul_lt_mul_of_pos_left h' hq]

end Replication.GraphMargin
end

/-!
# Splitting a two-way edge with integer residual allowances

An integer strict win can have residual below one when the losses
are fractional. Retaining the cell denominators gives the smaller
residuals needed for a split into two integral orientations.
-/
noncomputable section
namespace Replication.GraphMargin

def Ration (q : ℕ) (l k u v : ℝ) : Prop :=
  ∃ s : Shape.Cell (budget q), l*s.a = s.b ∧ k*s.d = s.c ∧ 1 ≤ u*s.a ∧ 1 ≤ v*s.d

theorem Ration.swap {q : ℕ} {l k u v : ℝ} (h : Ration q l k u v) :
    Ration q k l v u := by
  obtain ⟨s,hl,hk,hu,hv⟩ := h
  have le := s.left
  have ri := s.right
  have out := s.outside
  simp only [budget, one_mul] at le ri out
  exact ⟨⟨s.d,s.c,s.b,s.a,s.hd,s.ha,by rw [mul_comm, s.det, mul_comm s.b],
    by simp only [budget, one_mul]; omega, by simp only [budget, one_mul]; omega,
    by simp only [budget, one_mul]; omega⟩,hk,hl,hv,hu⟩

theorem ration_pure (q : ℕ) : Ration q q 0 1 1 := by
  refine ⟨⟨1,q,0,1,by decide,by decide,by simp,?_,?_,?_⟩,
    by simp,by simp,by simp,by simp⟩ <;> simp only [budget, one_mul] <;> omega

private theorem ration_one {a b c d l k x y u v p r Q : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (hdet : a*d = b*c+1)
    (hl : l*a = b) (hk : k*d = c) (hu : 1 ≤ u*a) (hv : 1 ≤ v*d)
    (hx : u+l*y ≤ x) (hy : v+k*x ≤ y) (hp : p = b+d-1) (hr : 0 ≤ r)
    (hq : Q ≤ p+r) :
    1+y-v-k*x ≤ x ∧ p*Q*(1+y-v-k*x) ≤ (p+r)*(x-(1+x-u-l*y)) := by
  have inv : x = a*d*(x-l*y) + b*d*(y-k*x) := by
    linear_combination -x*hdet + (b*x)*hk + (d*y)*hl
  have hp' : 1 ≤ p := by linarith
  have hp0 := zero_le_one.trans hp'
  have had : 1 ≤ a*d := one_le_mul_of_one_le_of_one_le ha hd
  have hbd : p ≤ b*d := by
    linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]
  have ud := mul_le_mul_of_nonneg_right hu (zero_le_one.trans hd)
  have vb := mul_le_mul_of_nonneg_right hv (zero_le_one.trans hb)
  have ex := mul_le_mul_of_nonneg_right had (show 0 ≤ x-l*y-u by linarith)
  have ey := mul_le_mul_of_nonneg_right hbd (show 0 ≤ y-k*x-v by linarith)
  have lower : (1+x-u-l*y) + p*(1+y-v-k*x) ≤ x := by linarith
  have fy : 0 ≤ 1+y-v-k*x := by linarith
  constructor
  · linarith [le_mul_of_one_le_left fy hp']
  · calc
      _ = Q * (p*(1+y-v-k*x)) := by ring
      _ ≤ (p+r) * (p*(1+y-v-k*x)) :=
        mul_le_mul_of_nonneg_right hq (mul_nonneg hp0 fy)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hp0 hr)

theorem ration_prices {a : ℕ} {l k x y u v : ℝ} (h : Ration a l k u v)
    (hl : 0 < l) (hk : 0 < k) (hx : u+l*y ≤ x) (hy : v+k*x ≤ y) :
    ∃ p r : ℝ, 0 < p ∧ 0 < r ∧
      (1+y-v-k*x ≤ x ∧ p*a*(1+y-v-k*x) ≤ (p+r)*(x-(1+x-u-l*y))) ∧
      (1+x-u-l*y ≤ y ∧ r*a*(1+x-u-l*y) ≤ (r+p)*(y-(1+y-v-k*x))) := by
  obtain ⟨s,el,ek,hu,hv⟩ := h
  have ha : 1 ≤ (s.a:ℝ) := by exact_mod_cast (show 1 ≤ s.a from s.ha)
  have hd : 1 ≤ (s.d:ℝ) := by exact_mod_cast (show 1 ≤ s.d from s.hd)
  have hb : 1 ≤ (s.b:ℝ) := by
    have pos : 0 < (s.b:ℝ) := by rw [← el]; exact mul_pos hl (zero_lt_one.trans_le ha)
    have hn : 0 < s.b := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ s.b from hn)
  have hc : 1 ≤ (s.c:ℝ) := by
    have pos : 0 < (s.c:ℝ) := by rw [← ek]; exact mul_pos hk (zero_lt_one.trans_le hd)
    have hn : 0 < s.c := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ s.c from hn)
  let p : ℝ := (s.b:ℝ)+s.d-1
  let r : ℝ := (s.c:ℝ)+s.a-1
  have hp : 0 < p := by unfold p; linarith
  have hr : 0 < r := by unfold r; linarith
  have det : (s.a:ℝ)*s.d = (s.b:ℝ)*s.c+1 := by exact_mod_cast s.det
  have hq : (a:ℝ) ≤ p+r := by
    have out := s.outside
    simp only [budget, one_mul] at out
    have z : (a:ℝ)+2 ≤ s.a+(s.b:ℝ)+(s.c+(s.d:ℝ)) := by
      exact_mod_cast (show a+2 ≤ s.a+s.b+(s.c+s.d) by omega)
    unfold p r
    linarith
  refine ⟨p,r,hp,hr,?_,?_⟩
  · exact ration_one ha hb hd det el ek hu hv hx hy rfl hr.le hq
  · exact ration_one hd hc ha (by linarith) ek el hv hu hy hx rfl hp.le (by linarith)

end Replication.GraphMargin
end

/-!
# Residual allowances in a strictly winning integer word

The losses in a row are integers except possibly for one two-way edge.
After clearing its denominator, the strict residual is a positive integer.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] {G : Graph I} {L : I → I → ℝ}

/-- Strict positivity alone implies that two-way edges form a matching. -/
theorem strict_matching {x : I → ℝ} (h : Form G L) (hx : 0 ≤ x)
    (hw : ∀ i, (∑ j, L i j * x j) < x i) {i j k : I}
    (hj : Mixed L i j) (hk : Mixed L i k) : j = k := by
  classical
  have large (u : I) (hu : Mixed L i u) : x i < 2 * (L i u * x u) := by
    have a : L u i * x i < x u :=
      (single_le_sum (f := fun v => L u v * x v)
        (fun v _ => mul_nonneg (h.2 u v).cell.nn (hx v)) (mem_univ i)).trans_lt (hw u)
    have b := (h.2 i u).cell.half hu.1 hu.2
    linarith [mul_le_mul_of_nonneg_right b (hx i),mul_lt_mul_of_pos_left a hu.1]
  by_contra bad
  have z := sum_le_sum_of_subset_of_nonneg (f := fun r => L i r * x r)
    (subset_univ ({j,k} : Finset I)) (fun r _ _ => mul_nonneg (h.2 i r).cell.nn (hx r))
  rw [sum_pair bad] at z
  linarith [large j hj,large k hk,hw i]

/-- Only the two-way entries need an explicit denominator certificate. -/
private theorem clear_row (h : Form G L) (n : I → ℕ) (i : I)
    (hi : (∑ j, L i j * (n j:ℝ)) < n i)
    {a : ℕ} (ha : 0 < a) (hd : ∀ j, Mixed L i j → ∃ b : ℕ, L i j * a = b) :
    1 ≤ ((n i:ℝ) - ∑ j, L i j * (n j:ℝ)) * a := by
  have den (j : I) : ∃ b : ℕ, L i j * a = b := by
    by_cases m : Mixed L i j
    · exact hd j m
    rcases (h.2 i j).cell.nn.eq_or_lt with e|e
    · exact ⟨0,by rw [← e,zero_mul,Nat.cast_zero]⟩
    have z : L j i = 0 :=
      le_antisymm (le_of_not_gt fun w => m ⟨e,w⟩) (h.2 j i).cell.nn
    obtain ⟨b,hb⟩ := Cell.whole (z ▸ (h.2 i j).cell)
    exact ⟨b*a,by rw [hb,Nat.cast_mul]⟩
  choose b hb using den
  have eq : (∑ j, L i j * (n j:ℝ)) * a = ((∑ j, b j * n j : ℕ) : ℝ) := by
    rw [sum_mul,Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_right_comm,hb,Nat.cast_mul]
  have lt := mul_lt_mul_of_pos_right hi (show 0 < (a:ℝ) by exact_mod_cast ha)
  rw [eq] at lt
  have int : (∑ j, b j * n j) < n i * a := by exact_mod_cast lt
  have one : ((∑ j, b j * n j : ℕ) : ℝ) + 1 ≤ (n i:ℝ) * a := by
    exact_mod_cast Nat.succ_le_of_lt int
  rw [sub_mul,eq]
  linarith

/-- Exact residuals seed every mixed allowance and each isolated row. -/
theorem seed (n : I → ℕ) (h : Form G L)
    (hw : ∀ i, (∑ j, L i j * (n j:ℝ)) < n i) :
    ∃ d : I → ℝ, (∀ i, 0 < d i) ∧
      (∀ i j, Mixed L i j → Ration (G.q i j) (L i j) (L j i) (d i) (d j)) ∧
      (∀ i, (∀ j, ¬ Mixed L i j) → 1 ≤ d i) ∧
      ∀ i, d i + ∑ j, L i j * (n j:ℝ) ≤ n i := by
  let d := fun i => (n i:ℝ) - ∑ j, L i j * (n j:ℝ)
  have same {i j k} (hj : Mixed L i j) (hk : Mixed L i k) : j = k :=
    strict_matching (x := fun i => (n i:ℝ)) h (fun _ => Nat.cast_nonneg _) hw hj hk
  refine ⟨d,fun i => sub_pos.mpr (hw i),?_,?_,fun i => (sub_add_cancel _ _).le⟩
  · intro i j m
    obtain ⟨s,hl,hk⟩ := h.2 i j
    refine ⟨s,hl,hk,clear_row h n i (hw i) s.ha ?_,clear_row h n j (hw j) s.hd ?_⟩
    · intro k mk
      rw [same mk m]
      exact ⟨s.b,hl⟩
    intro k mk
    rw [same mk (show Mixed L j i from ⟨m.2,m.1⟩)]
    exact ⟨s.c,hk⟩
  intro i no
  simpa [d] using clear_row h n i (hw i) (a := 1) one_pos (fun j hj => (no j hj).elim)

end Replication.GraphMargin
end

/-!
# Allowances for graph reduction

Unit row totals always suffice. Integer words also permit smaller
positive allowances at a two-way edge, controlled by its denominators.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] {L : I → I → ℝ} {G : Graph I} {x d : I → ℝ}

structure Ready (G : Graph I) (L : I → I → ℝ) (d : I → ℝ) : Prop where
  form : Form G L
  pos : ∀ i, 0 < d i
  mixed : ∀ i j, Mixed L i j → Ration (G.q i j) (L i j) (L j i) (d i) (d j)
  pure : ∀ i, (∀ j, ¬ Mixed L i j) → 1 ≤ d i

omit [Fintype I] in
lemma unit_ready (h : Form G L) : Ready G L (fun _ => 1) := by
  refine ⟨h,fun _ => one_pos,?_,fun _ _ => le_rfl⟩
  intro i j _
  obtain ⟨s,hl,hk⟩ := h.2 i j
  exact ⟨s,hl,hk,by rw [one_mul]; exact_mod_cast (show 1 ≤ s.a from s.ha),
    by rw [one_mul]; exact_mod_cast (show 1 ≤ s.d from s.hd)⟩

lemma Ready.row (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (i j : I) : d i + L i j*x j ≤ x i := by
  refine le_trans ?_ (congrFun he i).le
  exact add_le_add le_rfl (single_le_sum (f := fun r => L i r*x r)
    (fun r _ => mul_nonneg (h.form.2 i r).cell.nn (hx r)) (mem_univ j))

lemma Ready.pair (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    {i j k : I} (mj : Mixed L i j) (mk : Mixed L i k) : j = k := by
  apply strict_matching h.form hx _ mj mk
  intro u
  have en := congrFun he u
  unfold supply at en
  linarith [h.pos u]

variable [DecidableEq I]

def reset (d : I → ℝ) (i j u : I) : ℝ := if u = i ∨ u = j then 1 else d u

omit [Fintype I] in
lemma reset_pos (h : Ready G L d) (i j k : I) : 0 < reset d i j k := by
  unfold reset
  split
  · exact one_pos
  · exact h.pos k

end Replication.GraphMargin
end

/-!
# Replacing two-way edges by orientations

Split a mixed edge of minimum endpoint weight. Its external inputs
are all earlier than either endpoint. They stay bounded separately
in the two branches, while all later vertices need only an average bound.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
  {G : Graph I} {L : I → I → ℝ} {x d : I → ℝ} {i j : I}

/-- The new edge points from j to i. -/
def turn (L : I → I → ℝ) (i j : I) (q : ℕ) (u v : I) : ℝ :=
  if u = i ∧ v = j then q else if u = j ∧ v = i then 0 else L u v

omit [Fintype I] in
theorem turned (h : Form G L) (e : i ≠ j) : Form G (turn L i j (G.q i j)) := by
  constructor
  · intro u
    by_cases a : u = i
    · subst u; simp [turn,e,h.1]
    · simp [turn,a,h.1]
  intro u v
  by_cases a : u = i ∧ v = j
  · obtain ⟨rfl,rfl⟩ := a
    simpa [turn,e,e.symm] using pure (G.q u v)
  by_cases b : u = j ∧ v = i
  · obtain ⟨rfl,rfl⟩ := b
    rw [G.symm]
    simpa [turn,e,e.symm] using (pure (G.q v u)).swap
  have c : ¬ (v = i ∧ u = j) := fun g => b g.symm
  have d : ¬ (v = j ∧ u = i) := fun g => a g.symm
  simpa only [turn, ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right d] using h.2 u v

omit [Fintype I] in
theorem fewer {Q : ℕ} (e : i ≠ j) {u v : I}
    (h : Mixed (turn L i j Q) u v) : Mixed L u v ∧ u ≠ i ∨ Mixed L i v ∧ u = i ∧ v ≠ j := by
  by_cases a : u = i
  · subst u
    by_cases b : v = j
    · subst v
      simp [Mixed,turn,e,e.symm] at h
    · exact Or.inr ⟨by simpa [Mixed,turn,e,b] using h,rfl,b⟩
  · by_cases b : u = j ∧ v = i
    · obtain ⟨rfl,rfl⟩ := b
      simp [Mixed,turn,e,e.symm] at h
    · have c : ¬ (v = i ∧ u = j) := fun g => b g.symm
      exact Or.inl ⟨by simpa [Mixed,turn,a,b,c] using h,a⟩

lemma ready_turn (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (hm : Mixed L i j) : Ready G (turn L i j (G.q i j)) (reset d i j) := by
  have e : i ≠ j := by
    intro eq
    subst j
    exact hm.1.ne' (h.form.1 i)
  have avoid (u v) (m : Mixed (turn L i j (G.q i j)) u v) : u ≠ i ∧ u ≠ j := by
    rcases fewer e m with ⟨mu,ui⟩ | ⟨mu,_,vj⟩
    · refine ⟨ui,?_⟩
      intro t
      subst u
      have vv := h.pair hx he mu (show Mixed L j i from ⟨hm.2,hm.1⟩)
      subst v
      simp [Mixed, turn, e.symm] at m
    · exact (vj (h.pair hx he mu hm)).elim
  refine ⟨turned h.form e,reset_pos h i j,?_,?_⟩
  · intro u v m
    obtain ⟨ui,uj⟩ := avoid _ _ m
    obtain ⟨vi,vj⟩ := avoid v u ⟨m.2,m.1⟩
    simp [Mixed,turn,ui,uj,vi,vj] at m
    simpa [turn,reset,ui,uj,vi,vj] using h.mixed u v m
  · intro u no
    unfold reset
    split
    · exact le_rfl
    · rename_i ne
      push Not at ne
      apply h.pure
      intro v mv
      exact no v (by simpa [Mixed,turn,ne.1,ne.2] using mv)

def ext (L : I → I → ℝ) (x : I → ℝ) (i j : I) :=
  1 + ∑ k ∈ univ.erase j, L i k * x k

lemma ext_eq (he : supply d L x = x) (i j : I) :
    ext L x i j = 1 + x i - d i - L i j * x j := by
  have e := congrFun he i
  unfold supply at e
  rw [← add_sum_erase _ _ (mem_univ j)] at e
  unfold ext
  linarith

lemma ext_turn (e : i ≠ j) (Q : ℕ) (y : I → ℝ) :
    supply (reset d i j) (turn L i j Q) y i = ext L y i j + Q*y j ∧
    supply (reset d i j) (turn L i j Q) y j = ext L y j i := by
  constructor
  · unfold supply ext
    rw [← add_sum_erase _ _ (mem_univ j)]
    have z : (∑ k ∈ univ.erase j, turn L i j Q i k*y k) =
        ∑ k ∈ univ.erase j, L i k*y k := by
      exact sum_congr rfl fun k hk => by simp [turn,e,(mem_erase.mp hk).1]
    rw [z]
    simp [turn,reset]; ring
  · unfold supply ext
    rw [← add_sum_erase _ _ (mem_univ i)]
    have z : (∑ k ∈ univ.erase i, turn L i j Q j k*y k) =
        ∑ k ∈ univ.erase i, L j k*y k := by
      exact sum_congr rfl fun k hk => by simp [turn,e.symm,(mem_erase.mp hk).1]
    rw [z]
    simp [turn,e.symm,reset]

lemma untouched (u : I) (a : u ≠ i) (b : u ≠ j) (Q : ℕ) (y : I → ℝ) :
    supply (reset d i j) (turn L i j Q) y u = supply d L y u := by simp [supply,reset, turn,a,b]

lemma early_ext (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (hm : Mixed L i j) (hij : ext L x i j ≤ x j)
    {t : ℝ} (ht : t = min (x i) (x j))
    {y : I → ℝ} (hy : ∀ k, x k < t → y k ≤ x k) :
    ext L y i j ≤ ext L x i j := by
  apply add_le_add le_rfl
  apply sum_le_sum
  intro k hk
  rcases (h.form.2 i k).cell.nn.eq_or_lt with z|z
  · rw [← z, zero_mul, zero_mul]
  have u : ¬ Mixed L i k := fun m => (mem_erase.mp hk).1
    (h.pair hx he m hm)
  have b := single_le_sum (s := univ.erase j) (f := fun a => L i a*x a)
    (fun a _ => mul_nonneg (h.form.2 i a).cell.nn (hx a)) hk
  have kx := le_mul_of_one_le_left (hx k) (at_least_one h.form z u)
  have v : x k < ext L x i j := by unfold ext; linarith
  have w : x k < x i :=
    kx.trans_lt (by linarith [h.row hx he i k,h.pos i])
  rw [ht] at hy
  exact mul_le_mul_of_nonneg_left (hy k (lt_min w (v.trans_le hij))) z.le

omit [DecidableEq I] in
lemma early_step (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    {t : ℝ} (ht : ∀ u v, Mixed L u v → t ≤ x u)
    {y : I → ℝ} (hy : ∀ k, x k < t → y k ≤ x k) (u : I) (hu : x u < t) :
    supply d L y u ≤ x u := by
  refine le_trans ?_ (congrFun he u).le
  apply add_le_add le_rfl
  apply sum_le_sum
  intro k _
  rcases (h.form.2 u k).cell.nn.eq_or_lt with z|z
  · rw [← z, zero_mul, zero_mul]
  have b := at_least_one h.form z (fun w => hu.not_ge (ht _ _ w))
  have v := (le_mul_of_one_le_left (hx k) b).trans_lt (show L u k*x k < x u by linarith [h.row hx he u k,h.pos u])
  exact mul_le_mul_of_nonneg_left (hy k (v.trans hu)) z.le

omit [DecidableEq I] in
lemma average (h : Ready G L d) (he : supply d L x = x)
    {p r : ℝ} {y z : I → ℝ} (hb : ∀ k, p*y k + r*z k ≤ (p+r)*x k) (u : I) :
    p*supply d L y u + r*supply d L z u ≤ (p+r)*x u := by
  have w := sum_le_sum (s := univ) fun k _ =>
    mul_le_mul_of_nonneg_left (hb k) (h.form.2 u k).cell.nn
  have e : (p+r)*x u = (p+r)*supply d L x u := by rw [he]
  rw [e]
  simp only [supply, mul_add, mul_sum] at *
  simp only [mul_left_comm (L u _), sum_add_distrib] at w
  linarith


/-- Choose a mixed pair whose first endpoint has least weight among
all vertices incident to a mixed edge. -/
theorem branch (h : Ready G L d) (hx : 0 ≤ x) (he : supply d L x = x)
    (hm : Mixed L i j) (hs : ∀ u v, Mixed L u v → x i ≤ x u) :
    (∃ y, 0 ≤ y ∧ supply (reset d i j) (turn L i j (G.q i j)) y = y ∧ ∑ a, y a ≤ ∑ a, x a) ∨
    (∃ z, 0 ≤ z ∧ supply (reset d j i) (turn L j i (G.q j i)) z = z ∧ ∑ a, z a ≤ ∑ a, x a) := by
  have e : i ≠ j := by
    intro eq
    subst j
    exact hm.1.ne' (h.form.1 i)
  have rev : Mixed L j i := ⟨hm.2,hm.1⟩
  have small := hs _ _ rev
  obtain ⟨p,r,hp,hr,⟨bj,cp⟩,⟨bi,cr⟩⟩ :=
    ration_prices (h.mixed i j hm) hm.1 hm.2 (h.row hx he i j) (h.row hx he j i)
  rw [← ext_eq he j i] at bj cp cr
  rw [← ext_eq he i j] at bi cr cp
  rw [G.symm i j] at cr
  let P := fun y z : I → ℝ => (∀ k, x k < x i → y k ≤ x k ∧ z k ≤ x k) ∧
    y j ≤ ext L x j i ∧ z i ≤ ext L x i j
  have cl : IsClosed {w : (I → ℝ) × (I → ℝ) | P w.1 w.2} := by
    unfold P
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun k => isClosed_iInter fun _ => ?_) ?_
    · exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
    · exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
  have start : P 0 0 := by
    have nn (u v : I) : 0 ≤ ext L x u v := add_nonneg zero_le_one
      (sum_nonneg fun k _ => mul_nonneg (h.form.2 u k).cell.nn (hx k))
    exact ⟨fun k _ => ⟨hx k,hx k⟩,nn _ _,nn _ _⟩
  apply supply_bound (fun u v => ((turned h.form e).2 u v).cell)
    (fun u v => ((turned h.form e.symm).2 u v).cell)
    (reset_pos h i j) (reset_pos h j i) hp hr hx P cl start
  intro y z _ _ hP hb
  have sy (k) (hk : x k < x i) := (hP.1 k hk).1
  have sz (k) (hk : x k < x i) := (hP.1 k hk).2
  have ay := ext_turn (L := L) (d := d) e (G.q i j) y
  have az := ext_turn (L := L) (d := d) e.symm (G.q j i) z
  have ey := early_ext h hx he rev bj (min_eq_right small).symm sy
  have ez := early_ext h hx he hm bi (min_eq_left small).symm sz
  constructor
  · refine ⟨?_,ay.2.trans_le ey,az.2.trans_le ez⟩
    intro k hk
    have ki : k ≠ i := fun t => hk.ne (congrArg x t)
    have kj : k ≠ j := fun t => (hk.trans_le small).ne (congrArg x t)
    rw [untouched k ki kj, untouched k kj ki]
    exact ⟨early_step h hx he hs sy k hk,early_step h hx he hs sz k hk⟩
  · intro k
    by_cases ki : k = i
    · subst k
      rw [ay.1,az.2]
      have yi := early_ext h hx he hm bi (min_eq_left small).symm sy
      have w := mul_le_mul_of_nonneg_left hP.2.1 (mul_nonneg hp.le (Nat.cast_nonneg (G.q i j)))
      linarith [mul_le_mul_of_nonneg_left yi hp.le, mul_le_mul_of_nonneg_left ez hr.le]
    by_cases kj : k = j
    · subst k
      rw [ay.2,az.1]
      have zj := early_ext h hx he rev bj (min_eq_right small).symm sz
      have w := mul_le_mul_of_nonneg_left hP.2.2 (mul_nonneg hr.le (Nat.cast_nonneg (G.q j i)))
      linarith [mul_le_mul_of_nonneg_left ey hp.le, mul_le_mul_of_nonneg_left zj hr.le]
    rw [untouched k ki kj, untouched k kj ki]
    exact average h he hb k

end Replication.GraphMargin
end

/-!
# Orders and weighted paths

Each edge points from the earlier to the later vertex. The natural
recursion counts paths ending at a vertex, including its singleton
path. Extending a path along an edge multiplies its weight by the
edge's own forbidden length minus one.
-/

noncomputable section
namespace Replication.GraphMargin
open Finset

universe u
variable {I : Type u} [Fintype I]

omit [Fintype I] in
def ordered (G : Graph I) (f : I → ℕ) (i j : I) : ℝ :=
  if f j < f i then G.q i j else 0

omit [Fintype I] in
theorem order_form (G : Graph I) (f : I → ℕ) (hf : Function.Injective f) :
    Form G (ordered G f) := by
  refine ⟨fun i => by simp [ordered], fun i j => ?_⟩
  rcases lt_trichotomy (f j) (f i) with h|h|h
  · simpa [ordered, h, not_lt.mpr h.le] using pure (G.q i j)
  · obtain rfl := hf h
    simpa [ordered, G.diag] using pure 0
  · rw [G.symm]
    simpa [ordered, h, not_lt.mpr h.le] using (pure (G.q j i)).swap

/-- Path weight by last vertex. The term 1 counts the singleton path. -/
def paths (G : Graph I) (f : I → ℕ) (i : I) : ℕ :=
  1 + ∑ j, if _h : f j < f i then G.q i j * paths G f j else 0
termination_by f i

theorem paths_fixed (G : Graph I) (f : I → ℕ) :
    step (ordered G f) (fun i => (paths G f i : ℝ)) = fun i => (paths G f i : ℝ) := by
  funext i
  unfold step
  conv_rhs => rw [paths]
  push_cast
  apply congrArg (1 + ·)
  apply sum_congr rfl
  intro j _
  by_cases h : f j < f i <;> simp [ordered, h]

theorem order_feasible (G : Graph I) (f : I → ℕ) (_hf : Function.Injective f) :
    ∃ n : I → ℕ, step (ordered G f) (fun i => (n i:ℝ)) = fun i => (n i:ℝ) :=
  ⟨paths G f, paths_fixed G f⟩

/-- The triangular equations determine all real coordinates, without sign assumptions. -/
theorem order_unique (G : Graph I) (f : I → ℕ) {x y : I → ℝ}
    (hx : step (ordered G f) x = x) (hy : step (ordered G f) y = y) : x = y := by
  funext i
  induction i using (measure f).wf.induction with
  | h i ih =>
    refine (congrFun hx i).symm.trans (Eq.trans ?_ (congrFun hy i))
    unfold step
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : f j < f i
    · rw [ih j e]
    · simp [ordered, e]

theorem order_eq_paths (G : Graph I) (f : I → ℕ) {x : I → ℝ}
    (hx : step (ordered G f) x = x) : x = fun i => (paths G f i : ℝ) :=
  order_unique G f hx (paths_fixed G f)

end Replication.GraphMargin
end

/-!
# Extracting a vertex order from a pure graph form

An interaction with zero reverse loss has forward loss exactly q.
Every edge therefore increases the positive fixed point strictly.
Ranking its entries with arbitrary tie breaking recovers the orientation.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem Pattern.zero_reverse {q : ℕ} {l : ℝ} (h : Pattern q l 0) : l = q := by
  obtain ⟨s,hl,hk⟩ := h
  have hc : s.c = 0 := by simpa using hk.symm
  have ⟨ha,hd⟩ : s.a = 1 ∧ s.d = 1 := by simpa [hc] using s.det
  have left := s.left
  have outside := s.outside
  simp only [budget, one_mul, ha, hc, hd] at left outside
  have hb : s.b = q := by omega
  simpa [ha,hb] using hl

variable {I : Type*} [Fintype I] {L : I → I → ℝ} {G : Graph I} {x : I → ℝ}

/-- Break ties in a finite sequence while preserving every strict comparison. -/
private theorem rank_entries (x : I → ℝ) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i j, x i < x j → f i < f j := by
  let e := Fintype.equivFin I
  let S := fun i => univ.filter fun j => x j < x i
  let f := fun i => (S i).card * Fintype.card I + (e i).val
  have ordered_lt (i j : I) (h : x i < x j) : f i < f j := by
    have sub : S i ⊆ S j := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hk).2 h⟩
    have small : (S i).card < (S j).card := by
      apply card_lt_card
      exact (ssubset_iff_of_subset sub).mpr
        ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩,fun hi => lt_irrefl _ (mem_filter.mp hi).2⟩
    have cmp := Nat.mul_le_mul_right (Fintype.card I) small
    rw [Nat.succ_mul] at cmp
    unfold f
    have lim := (e i).isLt
    omega
  refine ⟨f,?_,ordered_lt⟩
  intro i j he
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · exact ((ordered_lt i j h).ne he).elim
  · have same : S i = S j := by simp only [S, h]
    unfold f at he
    rw [same] at he
    exact e.injective (Fin.ext (Nat.add_left_cancel he))
  · exact ((ordered_lt j i h).ne he.symm).elim

/-- In a pure feasible form each nonzero incoming loss comes from a
strictly earlier vertex in the order of the fixed point. -/
theorem sort_pure (h : Form G L) (hx : 0 ≤ x) (he : step L x = x)
    (hp : ∀ i j, ¬ Mixed L i j) :
    ∃ f : I → ℕ, Function.Injective f ∧ L = ordered G f := by
  obtain ⟨f,hf,rank⟩ := rank_entries x
  have back (i j : I) (hij : f i ≤ f j) : L i j = 0 := by
    refine le_antisymm (le_of_not_gt fun hl => ?_) (h.2 i j).cell.nn
    have z : L j i = 0 :=
      le_antisymm (le_of_not_gt fun hk => hp i j ⟨hl,hk⟩) (h.2 j i).cell.nn
    have eq := Pattern.zero_reverse (z ▸ h.2 i j)
    have natpos : 0 < G.q i j := by rw [eq] at hl; exact_mod_cast hl
    have one : 1 ≤ L i j := by rw [eq]; exact_mod_cast (show 1 ≤ G.q i j from natpos)
    have single := single_le_sum (s := univ) (f := fun k => L i k * x k)
      (fun k _ => mul_nonneg (h.2 i k).cell.nn (hx k)) (mem_univ j)
    apply hij.not_gt
    apply rank
    have row := congrFun he i
    unfold step at row
    linarith [le_mul_of_one_le_left (hx j) one]
  refine ⟨f,hf,?_⟩
  funext i j
  unfold ordered
  split
  · rename_i e
    exact Pattern.zero_reverse (back j i e.le ▸ h.2 i j)
  · rename_i e
    exact back i j (le_of_not_gt e)

end Replication.GraphMargin
end

/-!
# Reduction of every feasible form to an ordered path count
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I] {G : Graph I} {L : I → I → ℝ}

open scoped Classical in
def active (L : I → I → ℝ) : Finset I := univ.filter fun u => ∃ v, Mixed L u v

lemma mem_active (i : I) : i ∈ active L ↔ ∃ j, Mixed L i j := by
  classical
  simp [active]

lemma decreases [DecidableEq I] {x d : I → ℝ} (h : Ready G L d) (hx : 0 ≤ x)
    (he : supply d L x = x) {i j : I} (hm : Mixed L i j) (Q : ℕ) :
    (active (turn L i j Q)).card < (active L).card := by
  have e : i ≠ j := by
    intro eq
    subst j
    exact hm.1.ne' (h.form.1 i)
  have sub : active (turn L i j Q) ⊆ (active L).erase i := by
    intro u hu
    obtain ⟨v,hv⟩ := (mem_active u).mp hu
    rcases fewer e hv with ⟨m,ne⟩|⟨m,_,ne⟩
    · exact mem_erase.mpr ⟨ne,(mem_active _).mpr ⟨v,m⟩⟩
    · exact (ne (h.pair hx he m hm)).elim
  exact (card_le_card sub).trans_lt (card_erase_lt_of_mem ((mem_active i).mpr ⟨j,hm⟩))

/-- Minimize the number of vertices incident to two-way edges
within the given budget. Every remaining interaction then points forward. -/
theorem supplied_normal (G : Graph I) (L : I → I → ℝ) (x d : I → ℝ)
    (h : Ready G L d) (hx : 0 ≤ x) (hs : supply d L x ≤ x) :
    ∃ t : I → ℕ, Function.Injective t ∧ (∑ i, (paths G t i:ℝ)) ≤ ∑ i, x i := by
  classical
  let P := fun s : Finset I => ∃ A y b, Ready G A b ∧ 0 ≤ y ∧ supply b A y = y ∧
    (∑ i, y i) ≤ (∑ i, x i) ∧ active A = s
  obtain ⟨y,hy,hyx,ey⟩ := supply_below (fun a b => (h.form.2 a b).cell) h.pos hx hs
  have init : P (active L) := ⟨L,y,d,h,hy,ey,sum_le_sum (fun i _ => hyx i),rfl⟩
  obtain ⟨s,ms,minimal⟩ := exists_min_image (univ.powerset.filter P) Finset.card
    ⟨active L, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),init⟩⟩
  obtain ⟨A,z,c,ha,hz,ez,hc,eq⟩ := (mem_filter.mp ms).2
  subst s
  have no_mixed : ∀ u v, ¬ Mixed A u v := by
    intro u v m
    obtain ⟨i,hi,mi⟩ := exists_min_image (active A) z ⟨u,(mem_active _).mpr ⟨v,m⟩⟩
    obtain ⟨j,mj⟩ := (mem_active i).mp hi
    have best (a b : I) (w : Mixed A a b) : z i ≤ z a := mi a ((mem_active a).mpr ⟨b,w⟩)
    have impossible (a b : I) (w : Mixed A a b)
        (y : I → ℝ) (nn : 0 ≤ y) (e : supply (reset c a b) (turn A a b (G.q a b)) y = y)
        (le : ∑ k, y k ≤ ∑ k, z k) : False := by
      have good : P (active (turn A a b (G.q a b))) :=
        ⟨_,_,_,ready_turn ha hz ez w,nn,e,le.trans hc,rfl⟩
      exact (decreases ha hz ez w (G.q a b)).not_ge
        (minimal _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),good⟩))
    rcases branch ha hz ez mj best with ⟨w,n,e,k⟩|⟨w,n,e,k⟩
    · exact impossible i j mj w n e k
    · exact impossible j i ⟨mj.2,mj.1⟩ w n e k
  have unit : step A z ≤ z := by
    intro i
    exact (add_le_add (ha.pure i (no_mixed i)) le_rfl).trans_eq (congrFun ez i)
  obtain ⟨w,hw,hwz,ew⟩ := fixed_below (fun i j => (ha.form.2 i j).cell) hz unit
  obtain ⟨t,ht,rfl⟩ := sort_pure ha.form hw ew no_mixed
  rw [order_eq_paths G t ew] at hwz
  exact ⟨t,ht,(sum_le_sum fun i _ => hwz i).trans hc⟩

theorem normal (G : Graph I) (L : I → I → ℝ) (x : I → ℝ)
    (h : Form G L) (hx : 0 ≤ x) (hs : step L x ≤ x) :
    ∃ t : I → ℕ, Function.Injective t ∧ (∑ i, (paths G t i:ℝ)) ≤ ∑ i, x i :=
  supplied_normal G L x _ (unit_ready h) hx hs


end Replication.GraphMargin
end

/-!
# Sparsity for graph margins

Choose a smallest set of columns which achieves all row bounds at no
greater cost. A linear relation on it permits a cost-nonincreasing
perturbation up to the first zero coefficient. Thus the columns are
independent. If every column wins on at most one row, each row must
receive exactly one of the remaining columns.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
private theorem direction (g : I → J → ℝ) (s : Finset J)
    (h : ¬LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J)) :
    ∃ d : J → ℝ, (∀ i, ∑ j ∈ s, g i j * d j = 0) ∧
      0 ≤ ∑ j ∈ s, d j ∧ ∃ j ∈ s, 0 < d j := by
  obtain ⟨d, hzero, j, hj, hdj⟩ := not_linearIndepOn_finset_iff.mp h
  have hrow (i : I) : ∑ k ∈ s, g i k * d k = 0 := by
    simpa! only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_comm]
      using congrFun hzero i
  by_cases hd : 0 ≤ ∑ k ∈ s, d k
  · refine ⟨d, hrow, hd, ?_⟩
    by_contra! hbad
    exact hdj ((sum_eq_zero_iff_of_nonpos hbad).mp ((sum_nonpos hbad).antisymm hd) j hj)
  · refine ⟨fun k => -d k, fun i => ?_, ?_, ?_⟩
    · simp only [mul_neg, sum_neg_distrib, hrow, neg_zero]
    · rw [sum_neg_distrib]
      exact neg_nonneg.mpr (le_of_not_ge hd)
    · by_contra! hbad
      exact hd (sum_nonneg fun k hk => neg_nonpos.mp (hbad k hk))

omit [Fintype I] [Fintype J] in
private theorem eliminate [DecidableEq J] (g : I → J → ℝ) (s : Finset J)
    (h : ¬LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J)) (v : J → ℝ)
    (hv : ∀ j ∈ s, 0 ≤ v j) :
    ∃ j ∈ s, ∃ w : J → ℝ, (∀ k ∈ s.erase j, 0 ≤ w k) ∧
      (∑ k ∈ s.erase j, w k) ≤ ∑ k ∈ s, v k ∧
      ∀ i, ∑ k ∈ s.erase j, g i k * w k = ∑ k ∈ s, g i k * v k := by
  obtain ⟨d, hrow, hcost, k, hk, hdk⟩ := direction g s h
  obtain ⟨j, hj, hm⟩ := exists_min_image (s.filter fun k => 0 < d k)
    (fun k => v k / d k) ⟨k, mem_filter.mpr ⟨hk,hdk⟩⟩
  obtain ⟨hjs, hdj⟩ := mem_filter.mp hj
  let t := v j / d j
  have ht : 0 ≤ t := div_nonneg (hv j hjs) hdj.le
  let w := fun k => v k - t * d k
  have hw : w j = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hdj.ne').symm
  refine ⟨j, hjs, w, ?_, ?_, ?_⟩
  · intro a ha
    have has := (mem_erase.mp ha).2
    apply sub_nonneg.mpr
    by_cases hda : 0 < d a
    · exact (le_div_iff₀ hda).mp (hm a (mem_filter.mpr ⟨has,hda⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hda)).trans (hv a has)
  · rw [sum_erase s hw]
    simp only [w, sum_sub_distrib, ← mul_sum]
    exact sub_le_self _ (mul_nonneg ht hcost)
  · intro i
    rw [sum_erase s (a := j) (f := fun k => g i k * w k) (by simp only [hw, mul_zero])]
    calc
      _ = ∑ k ∈ s, (g i k * v k - t * (g i k * d k)) := by
        apply sum_congr rfl
        intro a _
        unfold w
        ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hrow, mul_zero, sub_zero]

/-- All totals can be preserved with at most as many columns as rows,
without increasing the sum of weights. This part allows arbitrary signs. -/
theorem sparse (g : I → J → ℝ) (u : J → ℝ) (hu : 0 ≤ u) :
    ∃ (s : Finset J) (v : J → ℝ), s.card ≤ Fintype.card I ∧
      (∀ j ∈ s, 0 ≤ v j) ∧ (∑ j ∈ s, v j) ≤ ∑ j, u j ∧
      ∀ i, ∑ j ∈ s, g i j * v j = ∑ j, g i j * u j := by
  classical
  let P := fun s : Finset J => ∃ v : J → ℝ, (∀ j ∈ s, 0 ≤ v j) ∧
    (∑ j ∈ s, v j) ≤ ∑ j, u j ∧ ∀ i, ∑ j ∈ s, g i j * v j = ∑ j, g i j * u j
  have all : P univ := ⟨u, fun j _ => hu j, le_rfl, fun _ => rfl⟩
  obtain ⟨s, hs, hm⟩ := exists_min_image (univ.powerset.filter P) Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), all⟩⟩
  obtain ⟨v, hv, hc, hr⟩ := (mem_filter.mp hs).2
  refine ⟨s,v,?_,hv,hc,hr⟩
  have hind : LinearIndepOn ℝ (fun j i => g i j) (↑s : Set J) := by
    by_contra h
    obtain ⟨j, hj, w, hw, hwc, hwr⟩ := eliminate g s h v hv
    have hs' : P (s.erase j) :=
      ⟨w, hw, hwc.trans hc, fun i => (hwr i).trans (hr i)⟩
    exact (card_erase_lt_of_mem hj).not_ge
      (hm _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hs'⟩))
  have basis : LinearIndependent ℝ (fun (j : s) i => g i j.val) := hind
  simpa only [Fintype.card_coe, Module.finrank_pi] using basis.fintype_card_le_finrank

/-- With one possible winner per column and positive totals, compression
gives exactly one distinct winning column for each row. -/
theorem compress (g : I → J → ℝ) (u : J → ℝ) (hu : 0 ≤ u)
    (hw : ∀ i, 1 ≤ ∑ j, g i j * u j)
    (hs : ∀ i k j, 0 < g i j → 0 < g k j → i = k) :
    ∃ (f : I → J) (x : I → ℝ), Function.Injective f ∧ (∀ i, 0 < g i (f i)) ∧
      0 ≤ x ∧ (∑ i, x i) ≤ ∑ j, u j ∧ ∀ i, 1 ≤ ∑ k, g i (f k) * x k := by
  classical
  obtain ⟨s, v, hcard, hv, hc, hr⟩ := sparse g u hu
  have winner (i : I) : ∃ j ∈ s, 0 < g i j := by
    by_contra! h
    have hn : ∑ j ∈ s, g i j * v j ≤ 0 :=
      sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg (h j hj) (hv j hj)
    rw [hr] at hn
    exact not_lt_of_ge hn (zero_lt_one.trans_le (hw i))
  choose f hf hpos using winner
  have hinj : Function.Injective f := by
    intro i k h
    exact hs i k (f k) (h ▸ hpos i) (hpos k)
  have heq : univ.image f = s := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => hf i
    · rw [card_image_of_injective _ hinj, card_univ]
      exact hcard
  refine ⟨f, fun i => v (f i), hinj, hpos, fun i => hv _ (hf i), ?_, ?_⟩
  · rw [← heq, sum_image hinj.injOn] at hc
    exact hc
  · intro i
    have e := hr i
    rw [← heq, sum_image hinj.injOn] at e
    exact (hw i).trans e.ge

end Replication.GraphMargin
end

/-!
# Reduction from arbitrary score tables to one probe per vertex

Positive single gains are bounded by one. There is no lower bound on
negative gains. A graph specifies an individual forbidden length per pair.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- All words through the specified length, including repeated probes. -/
structure Legal (G : Graph I) (g : I → J → ℝ) : Prop where
  cap : ∀ i j, g i j ≤ 1
  single : ∀ i k j, 0 < g i j → 0 < g k j → i = k
  block : ∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ G.q i k + 1 →
    (∑ j, g i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j:ℝ)) ≤ 0

/-- Every positive margin, scaled to unit totals, admits a bounded graph form. -/
theorem reduce_table (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (u : J → ℝ) (hu : 0 ≤ u) (hw : ∀ i, 1 ≤ ∑ j, g i j * u j) :
    ∃ L x, Form G L ∧ 0 ≤ x ∧ step L x ≤ x ∧ (∑ i, x i) ≤ ∑ j, u j := by
  classical
  obtain ⟨f,x,_,hf,hx,hc,hr⟩ := compress g u hu hw hg.single
  let U : I → I → ℝ := fun i j => (if i = j then 1 else 0) - g i (f j) / g i (f i)
  have hn (i j : I) : 0 ≤ U i j := by
    by_cases e : i = j
    · subst j
      simp [U, (hf i).ne']
    · have z : g i (f j) ≤ 0 := le_of_not_gt fun h => e (hg.single _ _ _ h (hf j))
      simpa [U,e] using neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg z (hf i).le)
  have hs : step U x ≤ x := by
    intro i
    have z : 1 ≤ (∑ j, g i (f j) * x j) / g i (f i) :=
      (one_le_div (hf i)).mpr ((hg.cap i _).trans (hr i))
    have e : ∑ j, U i j * x j = x i - (∑ j, g i (f j) * x j) / g i (f i) := by
      simp [U,sub_mul,ite_mul,sum_sub_distrib,div_mul_eq_mul_div]
      simp only [div_eq_mul_inv, sum_mul]
    unfold step
    rw [e]
    linarith
  have aux (i k : I) (e : i ≠ k) (m n : ℕ)
      (h : g i (f i) * m + g i (f k) * n ≤ 0) : (m:ℝ) ≤ U i k * n := by
    simp only [U, ite_eq_right e, zero_sub, neg_mul, div_mul_eq_mul_div, ← neg_div]
    apply (le_div_iff₀ (hf i)).mpr
    linarith
  have hb (i k : I) (e : i ≠ k) : Blocks (G.q i k) (U i k) (U k i) := by
    intro m n hm
    let w := fun j => (if j = f i then m else 0) + (if j = f k then n else 0)
    have z := hg.block i k e w (by simpa [w,sum_add_distrib] using hm)
    simp [w,mul_add,mul_ite,sum_add_distrib] at z
    exact z.imp (aux i k e m n) (fun h => aux k i e.symm n m (by rwa [add_comm]))
  obtain ⟨L,hL,h⟩ := refine_table G U x hn hs hx hb
  exact ⟨L,x,hL,hx,h,hc⟩

variable [DecidableEq I]

def gains (L : I → I → ℝ) (i j : I) : ℝ := (if i = j then 1 else 0) - L i j

theorem gains_sum (L : I → I → ℝ) (x : I → ℝ) (i : I) :
    ∑ j, gains L i j * x j = x i - ∑ j, L i j * x j := by
  simp [gains,sub_mul,ite_mul,sum_sub_distrib]

theorem legal_gains {G : Graph I} {L : I → I → ℝ} (h : Form G L) :
    Legal G (gains L) := by
  have hn (i j) := (h.2 i j).cell.nn
  have only (i j) (e : 0 < gains L i j) : i = j := by
    by_contra z
    simp only [gains, ite_eq_right z] at e
    linarith [hn i j]
  refine ⟨fun i j => ?_, fun i k j a b => (only i j a).trans (only k j b).symm, ?_⟩
  · unfold gains
    split <;> linarith [hn i j]
  intro i k e w hw
  have z := sum_le_sum_of_subset_of_nonneg (f := w)
    (subset_univ ({i,k} : Finset I)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair e] at z
  have neg (u v : I) (ht : (w u:ℝ) ≤ L u v * w v) :
      (∑ j, gains L u j * (w j:ℝ)) ≤ 0 := by
    rw [gains_sum]
    exact sub_nonpos.mpr (ht.trans (single_le_sum (f := fun j => L u j * (w j:ℝ))
      (fun j _ => mul_nonneg (hn u j) (Nat.cast_nonneg _)) (mem_univ v)))
  exact ((h.2 i k).blocks _ _ (z.trans hw)).imp (neg i k) (neg k i)

end Replication.GraphMargin
end

/-!
# The optimal margin from path counts

The normalization hypothesis in this module isolates the graph argument
from the optimization over arbitrary finite probe sets. The ordering,
its legal score table, its integer word and its probability distribution
are chosen before the competing experiment.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

universe u v
variable {I : Type u} [Fintype I]

private theorem div_total {J : Type*} [Fintype J] (a : J → ℝ) (c : ℝ) :
    (∑ j, a j) / c = ∑ j, a j / c := by
  simp only [div_eq_mul_inv, sum_mul]

def Cheapest (G : Graph I) (f : I → ℕ) : Prop :=
  Function.Injective f ∧ ∀ t : I → ℕ, Function.Injective t →
    ∑ i, paths G f i ≤ ∑ i, paths G t i

/-- Natural path counts admit a minimum even with unbounded rank labels. -/
theorem exists_cheapest (G : Graph I) : ∃ f, Cheapest G f := by
  let P := fun n : ℕ => ∃ f : I → ℕ, Function.Injective f ∧ ∑ i, paths G f i = n
  have hex : ∃ n, P n := by
    let e := Fintype.equivFin I
    exact ⟨_,fun i => (e i).val,fun _ _ h => e.injective (Fin.ext h),rfl⟩
  obtain ⟨f,hf,he⟩ := Nat.find_spec hex
  refine ⟨f,hf,fun t ht => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨t,ht,rfl⟩

/-- Every ordered gain table gives exactly one net unit on each row. -/
theorem unit_totals (G : Graph I) (f : I → ℕ) (i : I) :
    ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1 := by
  rw [gains_sum (ordered G f) (fun j => (paths G f j : ℝ))]
  have he := congrFun (paths_fixed G f) i
  unfold step at he
  linarith

/-- The same word is componentwise least among all strict wins on this table. -/
theorem least_word (G : Graph I) (f : I → ℕ) (w : I → ℕ)
    (hw : ∀ i, 0 < ∑ j, gains (ordered G f) i j * (w j : ℝ)) :
    ∀ i, paths G f i ≤ w i := by
  intro i
  induction i using (measure f).wf.induction with
  | h i ih =>
    have hrow := hw i
    rw [gains_sum (ordered G f) (fun j => (w j : ℝ)), sub_pos] at hrow
    have hlt : (∑ j, if f j < f i then G.q i j * w j else 0) < w i := by
      simp only [ordered, ite_mul, zero_mul] at hrow
      exact_mod_cast hrow
    rw [paths, add_comm]
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_lt (sum_le_sum ?_) hlt
    intro j _
    by_cases e : f j < f i
    · rw [dite_eq_left e, ite_eq_left e]
      exact Nat.mul_le_mul_left _ (ih j e)
    · simp [e]

def weight (G : Graph I) (f : I → ℕ) : ℝ := ∑ i, (paths G f i : ℝ)

def frequency (G : Graph I) (f : I → ℕ) (i : I) : ℝ :=
  (paths G f i : ℝ) / weight G f

theorem weight_pos [Nonempty I] (G : Graph I) (f : I → ℕ) : 0 < weight G f := by
  apply sum_pos _ univ_nonempty
  intro i _
  have hi : 0 < paths G f i := by rw [paths]; omega
  exact_mod_cast hi

theorem probability [Nonempty I] (G : Graph I) (f : I → ℕ) :
    frequency G f ∈ probSimplex I := by
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (weight_pos G f).le, ?_⟩
  simp only [frequency, ← div_total]
  exact div_self (weight_pos G f).ne'

theorem normalized_totals (G : Graph I) (f : I → ℕ) (i : I) :
    ∑ j, gains (ordered G f) i j * frequency G f j = 1 / weight G f := by
  simp only [frequency, ← mul_div_assoc, ← div_total, unit_totals]

/-- A single order certifies the optimum against all finite legal tables.
The shortest-word conclusion concerns only the indicated attaining table. -/
structure Optimal (G : Graph I) (f : I → ℕ) : Prop where
  cheapest : Cheapest G f
  positive : 0 < weight G f
  legal : Legal G (gains (ordered G f))
  word : ∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1
  least : ∀ w : I → ℕ, (∀ i, 0 < ∑ j, gains (ordered G f) i j * (w j : ℝ)) →
    ∀ i, paths G f i ≤ w i
  simplex : frequency G f ∈ probSimplex I
  attains : ∀ i, ∑ j, gains (ordered G f) i j * frequency G f j = 1 / weight G f
  upper : ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
    ∀ p ∈ probSimplex J, ∀ δ : ℝ, (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ 1 / weight G f

/-- Convert the graph reduction into an attained upper bound on every
continuous margin, with no a priori bound on the number of probes. -/
theorem optimum [Nonempty I] (G : Graph I)
    (normal : ∀ (L : I → I → ℝ) (x : I → ℝ), Form G L → 0 ≤ x → step L x ≤ x →
      ∃ t : I → ℕ, Function.Injective t ∧ (∑ i, (paths G t i:ℝ)) ≤ ∑ i, x i) :
    ∃ f, Optimal.{u,v} G f := by
  obtain ⟨f,hf⟩ := exists_cheapest G
  refine ⟨f,hf,weight_pos G f,legal_gains (order_form G f hf.1),
    unit_totals G f, least_word G f, probability G f, normalized_totals G f, ?_⟩
  intro J _ g hg p hp δ hw
  rcases le_or_gt δ 0 with h|h
  · exact h.trans (div_nonneg zero_le_one (weight_pos G f).le)
  let u := fun j => p j / δ
  have hu : 0 ≤ u := fun j => div_nonneg (hp.1 j) h.le
  have hw' (i : I) : 1 ≤ ∑ j, g i j * u j := by
    simp only [u, ← mul_div_assoc, ← div_total]
    exact (one_le_div h).mpr (hw i)
  obtain ⟨L,x,hL,hx,hs,hcost⟩ := reduce_table G g hg u hu hw'
  obtain ⟨t,ht,hbound⟩ := normal L x hL hx hs
  have cheap : weight G f ≤ weight G t := by
    unfold weight
    exact_mod_cast hf.2 t ht
  have total : ∑ j, u j = 1 / δ := by simp only [u, ← div_total, hp.2]
  have bound := cheap.trans (hbound.trans (hcost.trans_eq total))
  apply (le_div_iff₀ (weight_pos G f)).mpr
  rw [mul_comm]
  exact (le_div_iff₀ h).mp bound

end Replication.GraphMargin
end

noncomputable section
namespace Replication.Fiber
open Finset
variable {I J : Type*} [Fintype I]

/-- Expected scores. The same linear map acts on signed perturbations. -/
def mean (f : I → J → ℝ) (p : I → ℝ) (j : J) : ℝ := ∑ i, p i * f i j

end Replication.Fiber
end

/-!
# Support tests for robust hiding

Nonnegative observations suffice to test for one common protected
mixture. Their dependence on the required radius is affine.
-/

noncomputable section
namespace Replication.Fiber
open Finset

variable {I J E : Type*} [Fintype I] [Nonempty I] [Fintype J]
  [Fintype E] [Nonempty E]

def value (w z : J → ℝ) : ℝ := ∑ j, w j * z j

def height (f : I → J → ℝ) (w : J → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => value w (f i))

lemma value_le (f : I → J → ℝ) (w : J → ℝ) (i : I) :
    value w (f i) ≤ height f w :=
  le_sup' (fun a => value w (f a)) (mem_univ i)

lemma witness (f : I → J → ℝ) (w : J → ℝ) : ∃ i, height f w = value w (f i) := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty (fun i => value w (f i))
  exact ⟨i, h⟩

omit [Nonempty I] in
lemma value_mean (f : I → J → ℝ) (p : I → ℝ) (w : J → ℝ) :
    value w (mean f p) = ∑ i, p i * value w (f i) := by
  simp only [value, mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma upper (f : I → J → ℝ) {p : I → ℝ} (hp : p ∈ probSimplex I)
    (w : J → ℝ) : value w (mean f p) ≤ height f w := by
  rw [value_mean]
  calc
    _ ≤ ∑ i, p i * height f w := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (value_le f w i) (hp.1 i)
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

omit [Nonempty I] [Fintype J] in
lemma convex_means (f : I → J → ℝ) : Convex ℝ (mean f '' probSimplex I) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  refine ⟨_, convex_prob I hp hq ha hb hab, ?_⟩
  funext j
  simp only [mean, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, sum_add_distrib, mul_sum]

omit [Nonempty I] [Fintype J] in
lemma compact_means (f : I → J → ℝ) : IsCompact (mean f '' probSimplex I) := by
  refine (compact_prob I).image ?_
  unfold mean
  fun_prop

/-- Separation with no sign restrictions on the scores. -/
theorem support_iff (f : I → J → ℝ) (y : J → ℝ) :
    (∃ w ∈ probSimplex I, y ≤ mean f w) ↔
      ∀ c : J → ℝ, 0 ≤ c → value c y ≤ height f c := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩ c hc
    exact le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hc j))
      (upper f hp c)
  · intro h
    by_contra hn
    have sep : Disjoint (mean f '' probSimplex I) (Set.Ici y) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hle
      exact hn ⟨p, hp, hle⟩
    obtain ⟨L, u, v, hL, huv, hV⟩ := geometric_hahn_banach_compact_closed
      (convex_means f) (compact_means f) (convex_Ici y) isClosed_Ici sep
    have hy : v < L y := hV y Set.self_mem_Ici
    let c : J → ℝ := fun j => L (Pi.single j 1)
    have pos : 0 ≤ c := by
      intro j
      by_contra! bad
      change c j < 0 at bad
      let t := (L y - v) / (-c j)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.le) (neg_nonneg.mpr bad.le)
      have hstep : 0 ≤ (Pi.single j (1 : ℝ) : J → ℝ) :=
        fun i => (single_prob j).1 i
      have htV := hV (y + t • (Pi.single j 1 : J → ℝ))
        (le_add_of_nonneg_right (smul_nonneg ht hstep))
      rw [map_add, map_smul, smul_eq_mul] at htV
      change v < L y + t * c j at htV
      have hmul : t * (-c j) = L y - v := div_mul_cancel₀ _ (neg_ne_zero.mpr bad.ne)
      linarith
    have repr (z : J → ℝ) : L z = value c z := by
      conv_lhs => rw [pi_eq_sum_univ' z]
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    obtain ⟨i, hi⟩ := witness f c
    have hi' : f i ∈ mean f '' probSimplex I := by
      refine ⟨_, single_prob i, ?_⟩
      funext j
      simp [mean, Pi.single_apply]
    have hiL := hL (f i) hi'
    rw [repr] at hy hiL
    linarith [h c pos]

end Replication.Fiber
end

/-!
# From a margin bound to a single mixture

A universal bound against probability distributions on probes gives
a common mixture on the rivals, with the same bound on every probe.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset Fiber

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

theorem mixture (g : I → J → ℝ) (b : ℝ)
    (upper : ∀ p ∈ probSimplex J, ∀ δ : ℝ, (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ b) :
    ∃ w ∈ probSimplex I, ∀ j, (∑ i, w i * g i j) ≤ b := by
  classical
  let f := fun i j => -g i j
  let y : J → ℝ := fun _ => -b
  suffices hs : ∀ c : J → ℝ, 0 ≤ c → value c y ≤ height f c by
    obtain ⟨w,hw,le⟩ := (support_iff f y).mpr hs
    refine ⟨w,hw,fun j => ?_⟩
    simpa [mean,f,y,sum_neg_distrib] using le j
  intro c hc
  let s := ∑ j, c j
  obtain ⟨i,_,mi⟩ := exists_min_image univ (fun i => ∑ j, g i j * c j) univ_nonempty
  apply le_trans _ (value_le f c i)
  rcases (show 0 ≤ s from sum_nonneg fun j _ => hc j).eq_or_lt with hz|hz
  · have all := (sum_eq_zero_iff_of_nonneg (s := univ) (f := c) (fun j _ => hc j)).mp hz.symm
    simp [value, show ∀ j, c j = 0 from fun j => all j (mem_univ _)]
  let p := fun j => c j * s⁻¹
  have hp : p ∈ probSimplex J := by
    refine ⟨fun j => mul_nonneg (hc j) (inv_nonneg.mpr hz.le), ?_⟩
    simp only [p, ← sum_mul]
    exact mul_inv_cancel₀ hz.ne'
  have ub := upper p hp ((∑ j, g i j * c j) / s) (by
    intro k
    simp only [p, ← mul_assoc, ← sum_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mi k (mem_univ _)) (inv_nonneg.mpr hz.le))
  have a := (div_le_iff₀ hz).mp ub
  simp only [value, y, f, mul_neg, sum_neg_distrib, neg_le_neg_iff, ← sum_mul]
  simpa only [s, mul_comm] using a

end Replication.GraphMargin
end

/-!
# Keeping integer lengths in the graph reduction

For unit positive gains, independent minimization of the loss on each
ordered pair only increases the totals. The number of winning slots for
each vertex is unchanged when replacing the resulting losses by graph cells.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Scale all strict inequalities by a common factor to use the
unit-slack refinement, then cancel the scale on the same vector. -/
private theorem refine_strict (G : Graph I) (U : I → I → ℝ) (x : I → ℝ)
    (hn : ∀ i j, 0 ≤ U i j) (hx : 0 ≤ x)
    (hs : ∀ i, (∑ j, U i j * x j) < x i)
    (hb : ∀ i j, i ≠ j → Blocks (G.q i j) (U i j) (U j i)) :
    ∃ L, Form G L ∧ ∀ i, (∑ j, L i j * x j) < x i := by
  let d := fun i => x i - ∑ j, U i j * x j
  have hd (i : I) : 0 < d i := sub_pos.mpr (hs i)
  let c := 1 + ∑ i, (d i)⁻¹
  have nn (i : I) : 0 ≤ (d i)⁻¹ := (inv_pos.mpr (hd i)).le
  have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => nn i)
  have scale (A : I → I → ℝ) (i : I) :
      step A (fun j => c * x j) i = 1 + c * ∑ j, A i j * x j := by
    simp only [step,mul_sum,mul_left_comm c]
  have s : step U (fun j => c * x j) ≤ fun j => c * x j := by
    intro i
    have hi : (d i)⁻¹ ≤ c :=
      (single_le_sum (f := fun j => (d j)⁻¹) (fun j _ => nn j) (mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have ge := mul_le_mul_of_nonneg_right hi (hd i).le
    rw [inv_mul_cancel₀ (hd i).ne'] at ge
    rw [scale]
    unfold d at ge
    linarith
  obtain ⟨L,hL,le⟩ := refine_table G U _ hn s (fun i => mul_nonneg hc.le (hx i)) hb
  refine ⟨L,hL,fun i => ?_⟩
  have h := le i
  rw [scale] at h
  exact lt_of_mul_lt_mul_left (by linarith : c * (∑ j, L i j * x j) < c * x i) hc.le

/-- Uniform positive gains permit replacement by one probe per vertex
without increasing the length of a strict integer win. -/
theorem uniform_reduce (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (unit : ∀ i j, 0 < g i j → g i j = 1) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j:ℝ)) :
    ∃ (L : I → I → ℝ) (n : I → ℕ), Form G L ∧
      (∀ i, (∑ j, L i j * (n j:ℝ)) < n i) ∧ (∑ i, n i) ≤ ∑ j, w j := by
  classical
  have wins (i : I) : (univ.filter fun j => 0 < g i j).Nonempty := by
    by_contra h
    have nonpos (j : J) : g i j ≤ 0 :=
      le_of_not_gt fun e => h ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact (hw i).not_ge (sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (nonpos j) (Nat.cast_nonneg _))
  have best (i k : I) : ∃ j, 0 < g k j ∧ ∀ a, 0 < g k a → g i a ≤ g i j := by
    obtain ⟨j,hj,m⟩ := exists_max_image _ (g i) (wins k)
    exact ⟨j,(mem_filter.mp hj).2,fun a ha => m a (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
  choose f pos high using best
  let U := fun i k => (if i = k then 1 else 0) - g i (f i k)
  have nn (i k) : 0 ≤ U i k := by
    apply sub_nonneg.mpr
    split
    · exact hg.cap _ _
    · rename_i e
      exact le_of_not_gt fun h => e (hg.single _ _ _ h (pos i k))
  have blocked (i k : I) (e : i ≠ k) : Blocks (G.q i k) (U i k) (U k i) := by
    intro m n hm
    let v := fun j => (if j = f k i then m else 0) + (if j = f i k then n else 0)
    have z := hg.block i k e v (by simpa [v,sum_add_distrib] using hm)
    simp [v,mul_add,mul_ite,sum_add_distrib,unit _ _ (pos k i),unit _ _ (pos i k)] at z
    simp only [U,ite_eq_right e,ite_eq_right e.symm]
    rcases z with a | a
    · left; linarith
    · right; linarith
  let n := fun i => ∑ a, if 0 < g i a then w a else 0
  have cost : (∑ i, n i) ≤ ∑ a, w a := by
    unfold n
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    by_cases h : ∃ k, 0 < g k a
    · obtain ⟨k,hk⟩ := h
      rw [sum_eq_single k, ite_eq_left hk]
      · intro i _ e
        exact ite_eq_right (fun hi => e (hg.single _ _ _ hi hk))
      · simp
    push Not at h
    simp [not_lt.mpr (h _)]
  have strict (i : I) : (∑ k, U i k * (n k:ℝ)) < n i := by
    rw [← sub_pos, ← gains_sum U (fun k => (n k:ℝ))]
    refine (hw i).trans_le ?_
    simp only [n,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mul_sum]
    rw [sum_comm (s := (univ : Finset I))]
    apply sum_le_sum
    intro a _
    by_cases h : ∃ k, 0 < g k a
    · obtain ⟨k,hk⟩ := h
      rw [sum_eq_single k, ite_eq_left hk]
      · have eq : gains U i k = g i (f i k) := by simp [gains,U]
        rw [eq]
        exact mul_le_mul_of_nonneg_right (high i k a hk) (Nat.cast_nonneg _)
      · intro j _ e
        rw [ite_eq_right (show ¬0 < g j a from fun hj => e (hg.single _ _ _ hj hk)),mul_zero]
      · simp
    push Not at h
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (h i) (Nat.cast_nonneg _))
    exact sum_nonneg fun k _ => by rw [ite_eq_right (not_lt.mpr (h k)),mul_zero]
  obtain ⟨L,hL,hs⟩ := refine_strict G U (fun k => (n k:ℝ)) nn (fun _ => Nat.cast_nonneg _)
    strict blocked
  exact ⟨L,n,hL,hs,cost⟩

end Replication.GraphMargin
end

/-!
# Exact continuous margin for arbitrary finite pair restrictions

The reciprocal of the best margin is the smallest total weight of
increasing paths. For each legal experiment one rival distribution
bounds all its probes by the same margin.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

universe u v
variable {I : Type u} [Fintype I] [Nonempty I]

/-- The graph itself is the only input. The winning word on the
attaining table is componentwise least on that table. -/
theorem graph_margin (G : Graph I) : ∃ f, Optimal.{u,v} G f :=
  optimum G (normal G)

/-- The same order works against every finite experiment. The
blocking distribution may depend on the experiment. -/
theorem graph_mixture (G : Graph I) :
    ∃ f, Optimal.{u,v} G f ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
        ∃ w ∈ probSimplex I, ∀ j, (∑ i, w i * g i j) ≤ 1 / weight G f := by
  obtain ⟨f,h⟩ := graph_margin.{u,v} G
  exact ⟨f,h,fun g hg => mixture g _ (h.upper g hg)⟩


/-- The positive scores in a row are constant. Different rows can
have different scales. Losses can still vary arbitrarily. -/
def Uniform {J : Type v} (g : I → J → ℝ) : Prop :=
  ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ j, 0 < g i j → g i j = c

omit [Fintype I] [Nonempty I] in
theorem uniform_gains (G : Graph I) (f : I → ℕ) [DecidableEq I] :
    Uniform (gains (ordered G f)) := by
  intro i
  refine ⟨1,one_pos,fun j h => ?_⟩
  by_cases e : i = j
  · subst j
    simp [gains,ordered]
  simp only [gains,ite_eq_right e,ordered] at h
  split at h <;> linarith [Nat.cast_nonneg (α := ℝ) (G.q i j)]

omit [Nonempty I] in
theorem delay_bound {G : Graph I} {f : I → ℕ} (hf : Cheapest G f)
    {J : Type v} [Fintype J] (g : I → J → ℝ) (hg : Legal G g) (hu : Uniform g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j:ℝ)) :
    (∑ i, paths G f i) ≤ ∑ j, w j := by
  choose c hc he using hu
  let a := fun i j => g i j / c i
  have pos (i j) : 0 < a i j ↔ 0 < g i j := div_pos_iff_of_pos_right (hc i)
  have one (i j) (p : 0 < a i j) : a i j = 1 := by
    unfold a
    rw [he i j ((pos i j).mp p), div_self (hc i).ne']
  have eq (i) (b : J → ℕ) :
      ∑ j, a i j * (b j:ℝ) = (∑ j, g i j * (b j:ℝ)) / c i := by
    simp only [a,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,sum_mul]
  have legal : Legal G a := by
    refine ⟨fun i j => ?_,fun i k j p r => hg.single _ _ _ ((pos i j).mp p)
      ((pos k j).mp r),?_⟩
    · rcases le_or_gt (a i j) 0 with h|h
      · exact h.trans zero_le_one
      · exact (one i j h).le
    intro i k e b hb
    rw [eq,eq]
    exact (hg.block i k e b hb).imp
      (fun h => div_nonpos_of_nonpos_of_nonneg h (hc i).le)
      (fun h => div_nonpos_of_nonpos_of_nonneg h (hc k).le)
  obtain ⟨L,n,hL,hn,le⟩ := uniform_reduce G a legal one w
    (fun i => by rw [eq]; exact div_pos (hw i) (hc i))
  obtain ⟨d,hd,hm,hp,hs⟩ := seed n hL hn
  obtain ⟨t,ht,bt⟩ := supplied_normal G L (fun i => (n i:ℝ)) d
    ⟨hL,hd,hm,hp⟩ (fun i => Nat.cast_nonneg _) hs
  have b : (∑ i, paths G t i) ≤ ∑ i, n i := by exact_mod_cast bt
  exact (hf.2 _ ht).trans (b.trans le)

open scoped Classical in
/-- One experiment attains the best possible margin over all legal
experiments and the earliest joint win over row-uniform experiments. -/
theorem graph_delay (G : Graph I) :
    ∃ f, Optimal.{u,v} G f ∧ Uniform (gains (ordered G f)) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g → Uniform g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j:ℝ)) →
          (∑ i, paths G f i) ≤ ∑ j, w j := by
  obtain ⟨f,h⟩ := graph_margin.{u,v} G
  exact ⟨f,h,uniform_gains G f,fun g hg hu => delay_bound h.cheapest g hg hu⟩

end Replication.GraphMargin
end

/-!
# Three attained extrema for the same pair restrictions

The target t in the integer problem is specified before the experiment.
A strict positive total and a total of at least one are distinct conditions.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
universe u
variable {I : Type u} [Fintype I] [Nonempty I]

private theorem target_lower {G : Graph I} {f : I → ℕ} (opt : Optimal.{u,u} G f)
    {J : Type u} [Fintype J] (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (t : ℕ) (hw : ∀ i, (t : ℝ) ≤ ∑ j, g i j * (w j : ℝ)) :
    t * (∑ i, paths G f i) ≤ ∑ j, w j := by
  by_cases zero : (∑ j, w j) = 0
  · have z := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (w j))).mp zero
    obtain ⟨i⟩ := ‹Nonempty I›
    have ht : (t : ℝ) ≤ 0 := by simpa [fun j => z j (mem_univ j)] using hw i
    have he : t = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast ht)
    simp [he]
  let N : ℝ := ∑ j, (w j : ℝ)
  have pos : 0 < N := by unfold N; exact_mod_cast Nat.pos_of_ne_zero zero
  let p := fun j => (w j : ℝ) / N
  have div_sum (a : J → ℝ) : (∑ j, a j / N) = (∑ j, a j) / N := by
    simp only [div_eq_mul_inv, sum_mul]
  have hp : p ∈ probSimplex J := by
    refine ⟨fun j => div_nonneg (Nat.cast_nonneg _) pos.le, ?_⟩
    simp only [p, div_sum]
    exact div_self pos.ne'
  have h := opt.upper g hg p hp (t / N) (fun i => by
    simp only [p, ← mul_div_assoc, div_sum]
    exact div_le_div_of_nonneg_right (hw i) pos.le)
  have le := (div_le_div_iff₀ pos opt.positive).mp h
  rw [one_mul] at le
  unfold weight N at le
  exact_mod_cast le

end Replication.GraphMargin
end

public section
open Replication.GraphMargin

/-!
# Sharp common margin for pairwise exclusions

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The weight on a pair gives the maximum prohibited length minus one.
A word is a vector of natural multiplicities, allowing repeated probes.
The recursion on vertex ranks counts increasing paths including singletons.

The conclusion gives an optimal order, its explicit gain table and its
unit-score word. Normalizing that word attains the best simultaneous
margin. Against any competing table, a single distribution on vertices
certifies the bound for all probes at once. The integer conclusions
distinguish strict wins with row-constant positive gains from prescribed
absolute targets on arbitrary tables.
-/

namespace Graviterra.Delay
open scoped Classical
universe u

theorem graph_margin (I : Type u) [Fintype I] [Nonempty I]
    (q : I → I → ℕ) (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0) :
    let counts (f a : I → ℕ) :=
      ∀ i, a i = 1 + ∑ j, if f j < f i then q i j * a j else 0
    let legal (J : Type u) [Fintype J] (g : I → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let uniform (J : Type u) (g : I → J → ℝ) :=
      ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ j, 0 < g i j → g i j = c
    let simplex (J : Type u) [Fintype J] : Set (J → ℝ) :=
      { p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 }
    ∃ f a : I → ℕ, Function.Injective f ∧ counts f a ∧
      (∀ t b : I → ℕ, Function.Injective t → counts t b → (∑ i, a i) ≤ ∑ i, b i) ∧
      let P := ∑ i, a i
      let g₀ (i j : I) : ℝ := (if i = j then 1 else 0) -
        (if f j < f i then (q i j : ℝ) else 0)
      let p₀ (j : I) := (a j : ℝ) / (P : ℝ)
      0 < P ∧ legal I g₀ ∧ uniform I g₀ ∧
      (∀ i, ∑ j, g₀ i j * (a j : ℝ) = 1) ∧
      (∀ w : I → ℕ, (∀ i, 0 < ∑ j, g₀ i j * (w j : ℝ)) → ∀ i, a i ≤ w i) ∧
      p₀ ∈ simplex I ∧
      (∀ i, ∑ j, g₀ i j * p₀ j = 1 / (P : ℝ)) ∧
      ∀ (J : Type u) [Fintype J] (g : I → J → ℝ), legal J g →
        (∀ p ∈ simplex J, ∀ δ : ℝ,
          (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ 1 / (P : ℝ)) ∧
        (∃ π ∈ simplex I, ∀ j, (∑ i, π i * g i j) ≤ 1 / (P : ℝ)) ∧
        (uniform J g → ∀ w : J → ℕ,
          (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → P ≤ ∑ j, w j) ∧
        (∀ (w : J → ℕ) (t : ℕ),
          (∀ i, (t : ℝ) ≤ ∑ j, g i j * (w j : ℝ)) → t * P ≤ ∑ j, w j) := by
  intro counts legal uniform simplex
  let G : Replication.GraphMargin.Graph I := ⟨q, symm, diag⟩
  obtain ⟨f, opt, dual⟩ := Replication.GraphMargin.graph_mixture.{u,u} G
  have recEq (t : I → ℕ) : counts t (paths G t) := by
    intro i
    rw [paths]
    apply congrArg (1 + ·)
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : t j < t i <;> simp [G, h]
  have minimal : ∀ t b : I → ℕ, Function.Injective t → counts t b →
      (∑ i, paths G f i) ≤ ∑ i, b i := by
    intro t b ht hb
    have same : paths G t = b := by
      funext i
      induction i using (measure t).wf.induction with
      | h i ih =>
        rw [recEq t i, hb i]
        apply congrArg (1 + ·)
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : t j < t i
        · rw [ite_eq_left e, ite_eq_left e, ih j e]
        · rw [ite_eq_right e, ite_eq_right e]
    rw [← same]
    exact opt.cheapest.2 t ht
  refine ⟨f, paths G f, opt.cheapest.1, recEq f, minimal, ?_⟩
  intro P g₀ p₀
  have hp : (P : ℝ) = weight G f := by simp [P, weight]
  have prob : p₀ = frequency G f := by
    funext j
    dsimp only [p₀, frequency]
    rw [hp]
  refine ⟨?_, ⟨opt.legal.cap, opt.legal.single, opt.legal.block⟩,
    uniform_gains G f, opt.word, opt.least, ?_, ?_, ?_⟩
  · have pos := opt.positive
    rw [← hp] at pos
    exact_mod_cast pos
  · rw [prob]
    exact opt.simplex
  · rw [prob, hp]
    exact opt.attains
  · intro J _ g hg
    have h : Legal G g := ⟨hg.1, hg.2.1, hg.2.2⟩
    rw [hp]
    exact ⟨opt.upper g h, dual g h, fun hu => delay_bound opt.cheapest g h hu,
      target_lower opt g h⟩

end Graviterra.Delay
