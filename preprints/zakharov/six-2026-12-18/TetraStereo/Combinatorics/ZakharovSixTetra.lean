import Mathlib.Data.Nat.Basic

/-!
# Population arguments on the twenty sites of the side-three tetrahedron

The six-dimensional descent notes use upper bounds on sites and lines, geometric
specialization, and incidence counts. This file proves the incidence arguments
from explicit *local* hypotheses. In particular it assumes the line caps, the
middle-nine input and the saturation profile on a twenty-label section when
needed. It does not infer these geometric facts from algebraic admissibility.

Indices are zero-based. A triangle is numbered cyclically by u, v, w. For
example uv is the site 2u+v. In the tetrahedron, face i omits vertex i.
-/

namespace Zakharov.Six.Tetra

/-- Three corner loads, six noncorner edge loads, and a centroid. -/
structure Triangle where
  u : ℕ
  v : ℕ
  w : ℕ
  uv : ℕ
  vu : ℕ
  vw : ℕ
  wv : ℕ
  wu : ℕ
  uw : ℕ
  d : ℕ

namespace Triangle

variable (p : Triangle)

def mass : ℕ :=
  p.u + p.v + p.w + p.uv + p.vu + p.vw + p.wv + p.wu + p.uw + p.d

def lu : ℕ := p.vu + p.d + p.wu
def lv : ℕ := p.uv + p.d + p.wv
def lw : ℕ := p.uw + p.d + p.vw
def inner : ℕ := p.lu + p.lv + p.lw

/-- The only refinement of the side cap needed from the four-position
nine-label profiles is that the two interior entries cannot add to seven. -/
def Side (a x y b : ℕ) : Prop :=
  a + x + y + b ≤ 9 ∧ (a + x + y + b = 9 → x + y ≠ 7)

def Profiles : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,1,4,4), (0,3,3,3), (0,4,4,1), (1,2,2,4), (1,3,3,2),
   (1,4,1,3), (2,1,4,2), (2,2,2,3), (3,0,3,3)]

/-- Each of the nine-label patterns allowed by the four-position test
contributes a side satisfying the preceding predicate. -/
theorem side_of_profile {a x y b : ℕ}
    (h : a + x + y + b ≤ 8 ∨ (a,x,y,b) ∈ Profiles ∨ (b,y,x,a) ∈ Profiles) :
    Side a x y b := by
  simp only [Profiles, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  unfold Side
  omega

/-- Two residual heights. The last condition is the consequence of the
planar sum argument excluding six full noncorner sites. -/
structure Layer : Prop where
  corner : p.u ≤ 4 ∧ p.v ≤ 4 ∧ p.w ≤ 4
  rim : p.uv ≤ 4 ∧ p.vu ≤ 4 ∧ p.vw ≤ 4 ∧ p.wv ≤ 4 ∧ p.wu ≤ 4 ∧ p.uw ≤ 4
  center : p.d ≤ 4
  sides : Side p.u p.uv p.vu p.v ∧ Side p.v p.vw p.wv p.w ∧ Side p.w p.wu p.uw p.u
  lines : p.lu ≤ 9 ∧ p.lv ≤ 9 ∧ p.lw ≤ 9
  middleU : p.lu = 9 → p.mass ≤ 19 + p.u
  middleV : p.lv = 9 → p.mass ≤ 19 + p.v
  middleW : p.lw = 9 → p.mass ≤ 19 + p.w
  notFull : p.uv + p.vu + p.vw + p.wv + p.wu + p.uw < 24

variable {p}

theorem Layer.large (h : p.Layer) (hn : 24 ≤ p.mass) :
    p.lu ≤ 8 ∧ p.lv ≤ 8 ∧ p.lw ≤ 8 := by
  have := h.lines
  have := h.corner
  have := h.middleU
  have := h.middleV
  have := h.middleW
  omega

private theorem equal_pair {x y : ℕ} (hx : x ≤ 4) (hy : y ≤ 4)
    (h : 3 ≤ x ∧ 3 ≤ y) (hn : x + y ≠ 7) : x = y := by omega

/-- Two sums of three lines give a sharp bound on the centroid. -/
theorem Layer.centroid (h : p.Layer) (hn : 24 ≤ p.mass) :
    2 * p.mass + p.d ≤ 51 := by
  have hl := h.large hn
  have hs := h.sides
  unfold Side at hs
  unfold lu lv lw at hl
  unfold mass
  omega

/-- This avoids enumeration of all size-25 tables. At 25 the six rim loads
would be at least three and sum to 21 or 23. Saturated sides force each
adjacent pair of rim loads to be equal, so that sum must be even. -/
theorem Layer.mass_le (h : p.Layer) : p.mass ≤ 24 := by
  by_contra hn
  have hl := h.large (by omega)
  have hc := h.centroid (by omega)
  have hs := h.sides
  have hr := h.rim
  have hf := h.notFull
  unfold Side at hs
  unfold lu lv lw at hl
  unfold mass at hn hc
  have hsum : p.uv + p.vu + p.vw + p.wv + p.wu + p.uw = 21 ∨
      p.uv + p.vu + p.vw + p.wv + p.wu + p.uw = 23 := by omega
  have hs₁ := hs.1.2 (by omega)
  have hs₂ := hs.2.1.2 (by omega)
  have hs₃ := hs.2.2.2 (by omega)
  have h₁ := equal_pair hr.1 hr.2.1 (by omega) hs₁
  have h₂ := equal_pair hr.2.2.1 hr.2.2.2.1 (by omega) hs₂
  have h₃ := equal_pair hr.2.2.2.2.1 hr.2.2.2.2.2 (by omega) hs₃
  omega

/-- Two inner nines would force at least eight at the corners, which
leaves too little for the sum of the inner lines to exceed 25. -/
theorem Layer.small (h : p.Layer) (hn : p.mass = 23) :
    p.inner ≤ 25 := by
  have := h.lines
  have := h.middleU
  have := h.middleV
  have := h.middleW
  have := h.center
  have he : p.inner + p.u + p.v + p.w = p.mass + 2 * p.d := by
    unfold inner lu lv lw mass
    omega
  unfold inner at he ⊢
  omega

/-- The layer inequalities needed in the binary case, collected without
invoking the finite table counts in the manuscript. -/
theorem Layer.stats (h : p.Layer) (hn : 23 ≤ p.mass) :
    p.mass + p.d ≤ 27 ∧ p.mass + p.lu ≤ 32 ∧ p.mass + p.lv ≤ 32 ∧
    p.mass + p.lw ≤ 32 ∧ p.mass + p.inner ≤ 48 := by
  by_cases ht : p.mass = 23
  · have := h.small ht
    have := h.lines
    have := h.center
    omega
  · have := h.large (by omega)
    have := h.centroid (by omega)
    have := h.mass_le
    unfold inner
    omega

def add (q r : Triangle) : Triangle :=
  ⟨q.u + r.u, q.v + r.v, q.w + r.w, q.uv + r.uv, q.vu + r.vu,
   q.vw + r.vw, q.wv + r.wv, q.wu + r.wu, q.uw + r.uw, q.d + r.d⟩

private theorem add_stats (q r : Triangle) :
    (q.add r).mass = q.mass + r.mass ∧ (q.add r).d = q.d + r.d ∧
    (q.add r).lu = q.lu + r.lu ∧ (q.add r).lv = q.lv + r.lv ∧
    (q.add r).lw = q.lw + r.lw ∧ (q.add r).inner = q.inner + r.inner := by
  simp only [mass, inner, lu, lv, lw, add, true_and]
  omega

/-- Numerical inputs on an active nonterminal face. A high-mass face
must be binary by the local model bounds at the specified threshold. -/
structure Weak (q : Triangle) : Prop where
  cap : q.d ≤ 8
  lines : q.lu ≤ 18 ∧ q.lv ≤ 18 ∧ q.lw ≤ 18
  split : q.mass ≤ 46 ∨ ∃ r s : Triangle, r.Layer ∧ s.Layer ∧ q = r.add s

theorem Weak.stats (h : p.Weak) :
    p.mass ≤ 48 ∧ p.mass + p.d ≤ 54 ∧ p.mass + p.inner ≤ 100 ∧
    p.mass + p.lu ≤ 64 ∧ p.mass + p.lv ≤ 64 ∧ p.mass + p.lw ≤ 64 ∧
    (p.mass = 47 → p.inner ≤ 49) := by
  by_cases ht : p.mass ≤ 46
  · have := h.cap
    have := h.lines
    unfold inner
    omega
  obtain ⟨q, r, hq, hr, hp⟩ := h.split.resolve_left ht
  have had := add_stats q r
  rw [← hp] at had
  have mq := hq.mass_le
  have mr := hr.mass_le
  have sq := hq.stats (by omega)
  have sr := hr.stats (by omega)
  omega

/-- A straddled section in a nonrational face costs at most twenty.
The 6,8,6 profile is an explicit geometric input at equality. -/
def Profile (x d y : ℕ) : Prop :=
  x + d + y ≤ 20 ∧ (x + d + y = 20 → x = 6 ∧ d = 8 ∧ y = 6)

structure Regular (q : Triangle) : Prop where
  first : Profile q.vu q.d q.wu
  second : Profile q.uv q.d q.wv
  third : Profile q.uw q.d q.vw

theorem Regular.bound (h : p.Regular) : p.inner ≤ 60 := by
  have := h.first.1
  have := h.second.1
  have := h.third.1
  unfold inner lu lv lw
  omega

end Triangle

/-- The loads at the twenty sites of 3Δ₃. The diagonal b i i is ignored. -/
structure Table where
  a : Fin 4 → ℕ
  b : Fin 4 → Fin 4 → ℕ
  d : Fin 4 → ℕ

namespace Table

open Triangle
variable (p : Table)

def total : ℕ :=
  p.a 0 + p.a 1 + p.a 2 + p.a 3 +
  p.b 0 1 + p.b 0 2 + p.b 0 3 + p.b 1 0 + p.b 1 2 + p.b 1 3 +
  p.b 2 0 + p.b 2 1 + p.b 2 3 + p.b 3 0 + p.b 3 1 + p.b 3 2 +
  p.d 0 + p.d 1 + p.d 2 + p.d 3

private def triangleAt (i u v w : Fin 4) : Triangle :=
  ⟨p.a u, p.a v, p.a w, p.b u v, p.b v u, p.b v w, p.b w v, p.b w u, p.b u w, p.d i⟩

/-- The ten sites with coordinate i equal to zero. -/
def panel : Fin 4 → Triangle
  | 0 => p.triangleAt 0 1 2 3
  | 1 => p.triangleAt 1 0 2 3
  | 2 => p.triangleAt 2 0 1 3
  | 3 => p.triangleAt 3 0 1 2

def face (i : Fin 4) : ℕ := (p.panel i).mass

/-- For i ≠ j this is the three-site line with coordinates i = 0, j = 1. -/
def line (i j : Fin 4) : ℕ :=
  if i = j then 0 else
  match i, j with
  | 0, 1 | 1, 0 | 2, 0 | 3, 0 => (p.panel i).lu
  | 0, 2 | 1, 2 | 2, 1 | 3, 1 => (p.panel i).lv
  | _, _ => (p.panel i).lw

private def segment (i j : Fin 4) : ℕ :=
  p.a i + p.a j + p.b i j + p.b j i

/-- The common edge of faces i and j, with zero returned on the diagonal. -/
def edge : Fin 4 → Fin 4 → ℕ
  | 0, 1 | 1, 0 => p.segment 2 3
  | 0, 2 | 2, 0 => p.segment 1 3
  | 0, 3 | 3, 0 => p.segment 1 2
  | 1, 2 | 2, 1 => p.segment 0 3
  | 1, 3 | 3, 1 => p.segment 0 2
  | 2, 3 | 3, 2 => p.segment 0 1
  | _, _ => 0

/-- Site capacities and the inequality 2Fᵢ < N inherited from N > L(6). -/
structure Caps : Prop where
  a : ∀ i, p.a i ≤ 9
  b : ∀ i j, i ≠ j → p.b i j ≤ 9
  d : ∀ i, p.d i ≤ 9
  half : ∀ i, 2 * p.face i < p.total

theorem count_first :
    4 * p.total = 2 * p.face 0 +
      (p.face 1 + (p.panel 1).inner) + (p.face 2 + (p.panel 2).inner) +
      (p.face 3 + (p.panel 3).inner) + p.a 0 + 2 * p.d 0 := by
  simp only [total, face, panel, triangleAt, mass, inner, lu, lv, lw]
  omega

theorem count_last :
    4 * p.total =
      (p.face 0 + (p.panel 0).inner) + (p.face 1 + (p.panel 1).inner) +
      (p.face 2 + (p.panel 2).inner) + 2 * p.face 3 + p.a 3 + 2 * p.d 3 := by
  simp only [total, face, panel, triangleAt, mass, inner, lu, lv, lw]
  omega

variable {p}

/-- Two nonterminal faces (2 and 3) and at least one further nonrational
face (1). Only the line bound of twenty is needed on face 1. -/
theorem two_weak_le (h : p.Caps)
    (hn : (p.panel 1).inner ≤ 60) (h₂ : (p.panel 2).Weak) (h₃ : (p.panel 3).Weak) :
    p.total ≤ 114 := by
  have := p.count_first
  have := h.half 0
  have := h.half 1
  have := h.a 0
  have := h.d 0
  have c₂ : p.face 2 + (p.panel 2).inner ≤ 100 := h₂.stats.2.2.1
  have c₃ : p.face 3 + (p.panel 3).inner ≤ 100 := h₃.stats.2.2.1
  omega

/-- A pair of lines with a common endpoint y. Charge each of the two
lines twice, and charge the third line of each incident face once. When
u = 0, a pair of mass 39 is possible only if one of those third lines
loses at least one label. This distributes the exceptional-centroid
case across the three pairs without a split by the number of exceptions. -/
private theorem pair_bound {x y z d e l l' r r' u : ℕ}
    (h₁ : Profile x d y) (h₂ : Profile z e y)
    (h₃ : Profile l d l') (h₄ : Profile r e r')
    (he : x + z ≤ 10 + u) (hu : u ≤ 1) :
    2 * (x + d + y + (z + e + y)) + (l + d + l') + (r + e + r') ≤ 117 + u := by
  unfold Profile at *
  omega

private theorem pair_sum {u : ℕ}
    (h₀ : (p.panel 0).Regular) (h₁ : (p.panel 1).Regular)
    (h₂ : (p.panel 2).Regular) (hu : u ≤ 1)
    (e₀ : p.b 1 0 + p.b 2 0 ≤ 10 + u)
    (e₁ : p.b 0 1 + p.b 2 1 ≤ 10 + u)
    (e₂ : p.b 0 2 + p.b 1 2 ≤ 10 + u) :
    2 * ((p.panel 0).inner + (p.panel 1).inner + (p.panel 2).inner) ≤ 351 + 3 * u := by
  have a := pair_bound h₂.first h₁.first h₂.third h₁.third e₀ hu
  have b := pair_bound h₂.second h₀.first h₂.third h₀.third e₁ hu
  have c := pair_bound h₁.second h₀.second h₁.third h₀.third e₂ hu
  simp only [inner, lu, lv, lw, panel, triangleAt] at a b c ⊢
  omega

/-- Saturation in the three regular faces fixes all twelve noncorner edge
sites. Here only the six outer ones are needed for the population identity. -/
private theorem saturated {q : Triangle} (h : q.Regular) (hfull : q.inner = 60) :
    q.d = 8 ∧ q.uv = 6 ∧ q.vu = 6 ∧ q.vw = 6 ∧ q.wv = 6 ∧ q.uw = 6 ∧ q.wu = 6 := by
  have h₁ := h.first
  have h₂ := h.second
  have h₃ := h.third
  unfold Profile at h₁ h₂ h₃
  unfold inner lu lv lw at hfull
  omega

private theorem all_saturated (h₀ : (p.panel 0).Regular) (h₁ : (p.panel 1).Regular)
    (h₂ : (p.panel 2).Regular)
    (hs : (p.panel 0).inner + (p.panel 1).inner + (p.panel 2).inner = 180) :
    p.total = p.face 3 + p.a 3 + 60 ∧ (p.panel 3).inner = 36 + 3 * p.d 3 := by
  have := h₀.bound
  have := h₁.bound
  have := h₂.bound
  have s₀ := saturated h₀ (by omega)
  have s₁ := saturated h₁ (by omega)
  have s₂ := saturated h₂ (by omega)
  simp only [total, face, panel, triangleAt, inner, lu, lv, lw, mass] at s₀ s₁ s₂ ⊢
  omega

/-- The single nonterminal face case of the bound at 115. All face and
line incidences are computed from one table. -/
theorem one_weak_le (h : p.Caps)
    (h₀ : (p.panel 0).Regular) (h₁ : (p.panel 1).Regular)
    (h₂ : (p.panel 2).Regular) (h₃ : (p.panel 3).Weak) :
    p.total ≤ 115 := by
  by_contra hn
  have cnt := p.count_last
  have := h.half 0
  have := h.half 1
  have := h.half 2
  have := h.a 3
  have := h₀.bound
  have := h₁.bound
  have := h₂.bound
  have hu : p.face 3 + p.d 3 ≤ 54 := h₃.stats.2.1
  let u := 54 - (p.face 3 + p.d 3)
  have hu' : u + (p.face 3 + p.d 3) = 54 := by omega
  have deficit : 176 + 2 * u ≤ (p.panel 0).inner + (p.panel 1).inner + (p.panel 2).inner := by
    by_cases ht : p.total = 116 <;> omega
  by_cases small : u ≤ 1
  · have aux :
        p.face 3 + (p.b 1 0 + p.d 3 + p.b 2 0) ≤ 64 ∧
        p.face 3 + (p.b 0 1 + p.d 3 + p.b 2 1) ≤ 64 ∧
        p.face 3 + (p.b 0 2 + p.d 3 + p.b 1 2) ≤ 64 :=
      ⟨h₃.stats.2.2.2.1, h₃.stats.2.2.2.2.1, h₃.stats.2.2.2.2.2.1⟩
    have := pair_sum h₀ h₁ h₂ small (by omega) (by omega) (by omega)
    omega
  · have ht : p.total = 116 := by omega
    obtain ⟨hcnt, hi⟩ := all_saturated h₀ h₁ h₂ (by omega)
    have hl : p.face 3 = 47 → (p.panel 3).inner ≤ 49 := h₃.stats.2.2.2.2.2.2
    omega

/-! ### The isolated rational face

We use C,D,A,B = 0,1,2,3 respectively, where C is the isolated rational
face. Here the weaker local bound on A and B is used because the global
population has not yet been assumed to reach 116.
-/

/-- A version of the interval test at mass nine on the middle site. -/
def MiddleNine (x d y : ℕ) : Prop := d = 9 → x + d + y ≤ 19

private theorem end_small {x y d : ℕ} (h : MiddleNine x d y)
    (hx : x ≤ 9) (hy : y ≤ 9) (hd : d ≤ 9) (hs : x ≤ 4 ∨ y ≤ 4) :
    x + d + y ≤ 21 := by
  unfold MiddleNine at h
  omega

theorem partition_opposite :
    p.total = p.edge 0 1 + p.edge 2 3 + p.line 0 1 +
      p.line 1 0 + p.line 2 3 + p.line 3 2 := by
  simp (config := { decide := true }) only
    [ite_false, total, edge, segment, line, panel, triangleAt, lu, lw]
  omega

/-- The numerical obstruction for an irrational ratio when the two
rational faces have no common frame and their edge costs at most nine. -/
theorem irrational_le (h : p.Caps)
    (he : p.edge 0 1 ≤ 9) (he' : p.edge 2 3 ≤ 9)
    (ha : p.line 2 3 ≤ 18) (hb : p.line 3 2 ≤ 18)
    (hc : p.b 2 1 ≤ 4 ∨ p.b 3 1 ≤ 4) (hd : p.b 2 0 ≤ 4 ∨ p.b 3 0 ≤ 4)
    (mc : MiddleNine (p.b 2 1) (p.d 0) (p.b 3 1))
    (md : MiddleNine (p.b 2 0) (p.d 1) (p.b 3 0)) :
    p.total ≤ 96 := by
  have c : p.line 0 1 ≤ 21 :=
    end_small mc (h.b 2 1 (by decide)) (h.b 3 1 (by decide)) (h.d 0) hc
  have d : p.line 1 0 ≤ 21 :=
    end_small md (h.b 2 0 (by decide)) (h.b 3 0 (by decide)) (h.d 1) hd
  have := p.partition_opposite
  omega

theorem isolated_small_count :
    2 * p.total = p.face 1 + p.face 2 + p.line 2 1 + p.line 3 0 + p.line 3 2 + p.edge 0 3 +
      p.b 3 2 + p.b 2 3 + p.b 2 1 + p.b 1 3 + 2 * p.d 0 + p.d 1 := by
  simp (config := { decide := true }) only
    [ite_false, total, face, edge, segment, line, panel, triangleAt, mass, lu, lv, lw]
  omega

theorem isolated_full_count :
    2 * p.total = p.face 2 + p.face 3 + p.line 2 3 + p.line 3 2 + p.line 1 0 + p.edge 0 1 +
      p.b 3 2 + p.b 2 3 + p.b 3 1 + p.b 2 1 + 2 * p.d 0 + p.d 1 := by
  simp (config := { decide := true }) only
    [ite_false, total, face, edge, segment, line, panel, triangleAt, mass, lu, lw]
  omega

/-- Local consequences for a nonterminal face without any global mass
threshold. The mass bound expresses the binary or nonbinary alternative
using the dimension-four bound 4 L(4) < N. -/
structure Local (t : Table) (i : Fin 4) : Prop where
  mass : t.face i ≤ 48 ∨ 4 * t.face i < t.total + 88
  line : ∀ j, i ≠ j → t.line i j ≤ 18
  center : t.d i ≤ 8

/-- The capacities forced when the common primary direction is rational
on faces 1, 2, 3 after affine correction, but not on rational face 0. -/
structure Isolated (t : Table) : Prop where
  edge : ∀ i, i ≠ 0 → t.edge 0 i ≤ 9
  site : ∀ i j, i ≠ j → i ≠ 0 → j ≠ 0 → t.b i j ≤ 4

/-- The ≤101 count for the remaining common-direction case with two
rational faces, under the stated isolation and local hypotheses. -/
theorem isolated_le (h : p.Caps) (hi : p.Isolated)
    (ha : p.Local 2) (hb : p.Local 3)
    (hm : MiddleNine (p.b 2 0) (p.d 1) (p.b 3 0)) :
    p.total ≤ 101 := by
  have := ha.mass
  have := h.d 0
  have := h.d 1
  have := hi.site 3 2 (by decide) (by decide) (by decide)
  have := hi.site 2 3 (by decide) (by decide) (by decide)
  have := hi.site 2 1 (by decide) (by decide) (by decide)
  have := hb.line 2 (by decide)
  by_cases full : p.d 1 = 9
  · have := p.isolated_full_count
    have := hi.site 3 1 (by decide) (by decide) (by decide)
    have := hi.edge 1 (by decide)
    have := hb.mass
    have := ha.line 3 (by decide)
    have : p.line 1 0 ≤ 19 := hm full
    omega
  · have := p.isolated_small_count
    have := hi.site 1 3 (by decide) (by decide) (by decide)
    have := hi.edge 3 (by decide)
    have := h.half 1
    have := ha.line 1 (by decide)
    have := hb.line 0 (by decide)
    omega

/-- Re-express the cross-edge deficit identity as a sum of loads. The four
cross edges link {0,1} with {2,3}. -/
theorem cross_count :
    2 * p.total = p.edge 0 2 + p.edge 0 3 + p.edge 1 2 + p.edge 1 3 +
      (p.b 0 2 + p.b 0 3 + p.b 1 2 + p.b 1 3) +
      (p.line 2 0 + p.line 2 1 + p.line 3 0 + p.line 3 1) +
      2 * (p.b 2 3 + p.b 3 2 + p.d 0 + p.d 1) := by
  simp (config := { decide := true }) only
    [ite_false, total, edge, segment, line, panel, triangleAt, lu, lv]
  omega

/-- If the four cross edges all have height rank at most two, then this
numerical contradiction forces at most 96 labels. Only two instances
of the middle-nine rule are needed. -/
theorem cross_le (h : p.Caps) (ha : p.Local 2) (hb : p.Local 3)
    (e : p.edge 0 2 ≤ 9 ∧ p.edge 0 3 ≤ 9 ∧ p.edge 1 2 ≤ 9 ∧ p.edge 1 3 ≤ 9)
    (m : p.b 0 2 ≤ 4 ∧ p.b 0 3 ≤ 4 ∧ p.b 1 2 ≤ 4 ∧ p.b 1 3 ≤ 4)
    (m₀ : MiddleNine (p.b 1 2) (p.d 0) (p.b 3 2))
    (m₁ : MiddleNine (p.b 0 2) (p.d 1) (p.b 3 2)) :
    p.total ≤ 96 := by
  have := p.cross_count
  have := h.b 2 3 (by decide)
  have := h.b 3 2 (by decide)
  have := h.d 0
  have := h.d 1
  have := ha.line 0 (by decide)
  have := ha.line 1 (by decide)
  have := hb.line 0 (by decide)
  have := hb.line 1 (by decide)
  unfold MiddleNine at m₀ m₁
  omega

/-! ### Inactive faces and the graph of large edges

These lemmas supply the numerical input to the inactive-face argument
after permuting vertex labels so that the inactive face is 0 and its
exceptional coordinate is 1. The geometric classification of supports
and specialization of large lines are separate steps.
-/

private theorem triple_upper {x y d : ℕ} (h : MiddleNine x d y)
    (hx : x ≤ 9) (hy : y ≤ 9) (hd : d ≤ 9) : x + d + y ≤ 26 := by
  unfold MiddleNine at h
  omega

/-- Type 1. The layer with coordinate 1 equal to one costs at most 51.
At total mass at least 116, each of its three sides costs 25 or 26. -/
theorem thin_face (h : p.Caps) (hn : 116 ≤ p.total)
    (hmiss : p.a 1 + p.b 1 2 + p.b 1 3 = 0)
    (m₀ : MiddleNine (p.b 2 1) (p.d 0) (p.b 3 1))
    (m₂ : MiddleNine (p.b 0 1) (p.d 2) (p.b 3 1))
    (m₃ : MiddleNine (p.b 0 1) (p.d 3) (p.b 2 1)) :
    56 ≤ p.face 1 ∧ 0 < p.b 1 0 ∧
    25 ≤ p.line 0 1 ∧ p.line 0 1 ≤ 26 ∧
    25 ≤ p.line 2 1 ∧ p.line 2 1 ≤ 26 ∧
    25 ≤ p.line 3 1 ∧ p.line 3 1 ≤ 26 := by
  have balance : p.total = p.face 1 + p.b 1 0 +
      (p.b 0 1 + p.b 2 1 + p.b 3 1 + p.d 0 + p.d 2 + p.d 3) := by
    simp only [total, face, panel, triangleAt, mass]
    omega
  have := h.b 0 1 (by decide)
  have := h.b 2 1 (by decide)
  have := h.b 3 1 (by decide)
  have := h.b 1 0 (by decide)
  have := h.d 0
  have := h.d 2
  have := h.d 3
  have := h.half 1
  unfold MiddleNine at m₀ m₂ m₃
  simp (config := { decide := true }) only [ite_false, line, panel, triangleAt, lu, lv]
  omega

/-- Types 3 and 4 force at least four missing sites off face 1. -/
theorem sparse_face (h : p.Caps)
    (hmiss : p.a 1 + p.b 2 1 + p.b 3 1 + p.d 0 = 0 ∨
      p.b 1 2 + p.b 1 3 + p.b 2 1 + p.b 3 1 + p.d 0 = 0) :
    p.total ≤ 107 := by
  have := h.half 1
  have := h.a 1
  have := h.b 0 1 (by decide)
  have := h.b 1 0 (by decide)
  have := h.b 1 2 (by decide)
  have := h.b 1 3 (by decide)
  have := h.d 2
  have := h.d 3
  have bal : p.total = p.face 1 + p.a 1 + p.b 0 1 + p.b 1 0 + p.b 1 2 +
      p.b 1 3 + p.b 2 1 + p.b 3 1 + p.d 0 + p.d 2 + p.d 3 := by
    simp only [total, face, panel, triangleAt, mass]
    omega
  omega

/-- Type 2. The two lines at least 23 are straddled, as witnessed by the
opposite edge and the two positive sums in this conclusion. The other two
lines cost at least 20 and are therefore terminal by the local line test. -/
theorem missing_edge (h : p.Caps) (hn : 116 ≤ p.total) (he : p.edge 0 1 = 0)
    (m₀ : MiddleNine (p.b 2 1) (p.d 0) (p.b 3 1))
    (m₁ : MiddleNine (p.b 2 0) (p.d 1) (p.b 3 0)) :
    23 ≤ p.line 3 2 ∧ 23 ≤ p.line 2 3 ∧
    0 < p.edge 2 3 ∧ 0 < p.b 2 0 + p.b 2 1 ∧ 0 < p.b 3 0 + p.b 3 1 ∧
    20 ≤ p.line 0 1 ∧ 20 ≤ p.line 1 0 := by
  have := h.b 0 2 (by decide)
  have := h.b 0 3 (by decide)
  have := h.b 1 2 (by decide)
  have := h.b 1 3 (by decide)
  have h₂₀ := h.b 2 0 (by decide)
  have h₂₁ := h.b 2 1 (by decide)
  have h₃₀ := h.b 3 0 (by decide)
  have h₃₁ := h.b 3 1 (by decide)
  have := h.d 0
  have := h.d 1
  have := h.d 2
  have := h.d 3
  have := h.half 2
  have := h.half 3
  have := triple_upper m₀ h₂₁ h₃₁ (h.d 0)
  have := triple_upper m₁ h₂₀ h₃₀ (h.d 1)
  have ht₂ : p.total = p.face 2 + p.edge 0 1 - p.a 3 +
      (p.b 0 2 + p.b 1 2 + p.b 2 0 + p.b 2 1 + p.d 0 + p.d 1 + p.d 3) := by
    simp only [total, face, panel, triangleAt, mass, edge, segment]
    omega
  have ht₃ : p.total = p.face 3 + p.edge 0 1 - p.a 2 +
      (p.b 0 3 + p.b 1 3 + p.b 3 0 + p.b 3 1 + p.d 0 + p.d 1 + p.d 2) := by
    simp only [total, face, panel, triangleAt, mass, edge, segment]
    omega
  have ht := p.partition_opposite
  simp (config := { decide := true }) only [ite_false, line, panel, triangleAt, lu, lw] at ht ⊢
  omega

/-- A cut separating two pairs has at least one edge of size ten unless
the total is at most 108. -/
theorem split_cut (h : p.Caps)
    (hs : p.edge 0 2 ≤ 9 ∧ p.edge 0 3 ≤ 9 ∧ p.edge 1 2 ≤ 9 ∧ p.edge 1 3 ≤ 9) :
    p.total ≤ 108 := by
  have := h.b 0 1 (by decide)
  have := h.b 1 0 (by decide)
  have := h.b 2 3 (by decide)
  have := h.b 3 2 (by decide)
  have := h.d 0
  have := h.d 1
  have := h.d 2
  have := h.d 3
  simp only [edge, segment] at hs
  unfold total
  omega

/-- If face 0 has no link of size ten, its exterior has at least 80
labels, the threshold for the large-exterior argument. -/
theorem single_cut (h : p.Caps) (hn : 116 ≤ p.total)
    (hs : p.edge 0 1 ≤ 9 ∧ p.edge 0 2 ≤ 9 ∧ p.edge 0 3 ≤ 9) :
    p.face 0 + 80 ≤ p.total := by
  have := h.d 0
  simp only [edge, segment] at hs
  simp only [face, panel, triangleAt, mass]
  omega

end Table

end Zakharov.Six.Tetra
