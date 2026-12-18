import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-!
# Signed diagonal transfer on the cube in the six-dimensional descent

The scalar discrepancy identities apply in any additive commutative group,
in particular in the quotient of the height values by rational values.  The
space calculation uses a three-dimensional vector space of covectors (over ℚ
in the application).  It treats full occupancy of the eight vertices.  The
analytic and counting inputs about the face spaces are kept explicit.
-/

namespace Zakharov.Six.Cube

section Squares

variable {H : Type*} [AddCommGroup H]

/-- Red diagonal minus blue diagonal. -/
def diagonal (a b c d : H) := (a + b) - (c + d)

/-- The colors are the two parity classes.  This is valid in the quotient
without choosing representatives compatible across diagonals. -/
theorem opposite_sums (r₀ r₁ r₂ r₃ b₀ b₁ b₂ b₃ : H) :
    diagonal r₀ r₁ b₂ b₃ + diagonal r₂ r₃ b₀ b₁ =
      diagonal r₀ r₂ b₁ b₃ + diagonal r₁ r₃ b₀ b₂ ∧
    diagonal r₀ r₁ b₂ b₃ + diagonal r₂ r₃ b₀ b₁ =
      diagonal r₀ r₃ b₁ b₂ + diagonal r₁ r₂ b₀ b₃ := by
  unfold diagonal
  constructor <;> abel

/-- Three neighboring faces and one far face already suffice for
global affine interpolation on the eight vertices.  The origin is red
and the three single-coordinate vertices are blue. -/
theorem affine_vertices (r₀ r₁ r₂ r₃ b₀ b₁ b₂ b₃ : H)
    (hx : diagonal r₀ r₁ b₂ b₃ = 0)
    (hy : diagonal r₀ r₂ b₁ b₃ = 0)
    (hz : diagonal r₀ r₃ b₁ b₂ = 0)
    (hfar : diagonal r₂ r₃ b₀ b₁ = 0) :
    ∃ o x y z : H, r₀ = o ∧ b₁ = o + x ∧ b₂ = o + y ∧ b₃ = o + z ∧
      r₁ = o + y + z ∧ r₂ = o + x + z ∧ r₃ = o + x + y ∧
      b₀ = o + x + y + z := by
  unfold diagonal at *
  have h₁ := eq_sub_of_add_eq' (sub_eq_zero.mp hx)
  have h₂ := eq_sub_of_add_eq' (sub_eq_zero.mp hy)
  have h₃ := eq_sub_of_add_eq' (sub_eq_zero.mp hz)
  have h₀ := eq_sub_of_add_eq (sub_eq_zero.mp hfar).symm
  refine ⟨r₀, b₁ - r₀, b₂ - r₀, b₃ - r₀, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · abel
  · abel
  · abel
  · rw [h₁]
    abel
  · rw [h₂]
    abel
  · rw [h₃]
    abel
  · rw [h₀, h₂, h₃]
    abel

end Squares

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The vertex data of a face.  The map takes a height covector to its
value on the signed diagonal relation modulo rational values. -/
structure Face (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  within : Submodule K V
  d : V →ₗ[K] W
  g : Submodule K V
  restrict : g ≤ within ⊓ LinearMap.ker d

def Face.exterior (a : Face K V W) := a.within ⊓ LinearMap.ker a.d

/-- A pair of opposite faces. -/
structure Pair (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  a : Face K V W
  b : Face K V W

namespace Pair

variable (p q : Pair K V W)

/-- Common constraint from all eight vertices and the sum of the two
diagonal relations. -/
def core := (p.a.within ⊓ p.b.within) ⊓ LinearMap.ker (p.a.d + p.b.d)

def common := p.a.g ⊓ p.b.g

theorem common_le : p.common ≤ p.core := by
  intro v hv
  obtain ⟨ha, hb⟩ := hv
  obtain ⟨wa, da⟩ := p.a.restrict ha
  obtain ⟨wb, db⟩ := p.b.restrict hb
  exact ⟨⟨wa, wb⟩, show p.a.d v + p.b.d v = 0 by
    rw [LinearMap.mem_ker.mp da, LinearMap.mem_ker.mp db, add_zero]⟩

/-- Subtracting a known diagonal from the total transports a reading to
the opposite exterior. -/
theorem transfer : p.core ⊓ p.a.g ≤ p.b.exterior := by
  intro v hv
  obtain ⟨⟨hw, hd⟩, ha⟩ := hv
  refine ⟨hw.2, ?_⟩
  have h : p.a.d v + p.b.d v = 0 := hd
  rw [LinearMap.mem_ker.mp (p.a.restrict ha).2, zero_add] at h
  exact h

theorem opposite_top (h : p.a.g = ⊤) :
    p.b.exterior = p.core ∧ p.common = p.b.g := by
  have ha : ∀ v, v ∈ p.a.g := by simp [h]
  refine ⟨le_antisymm ?_ (fun v hv => p.transfer ⟨hv, ha v⟩), by simp [common, h]⟩
  intro v hv
  obtain ⟨wb, db⟩ := hv
  obtain ⟨wa, da⟩ := p.a.restrict (ha v)
  exact ⟨⟨wa, wb⟩, show p.a.d v + p.b.d v = 0 by
    rw [LinearMap.mem_ker.mp da, LinearMap.mem_ker.mp db, add_zero]⟩

/-- Each of the two opposite pairs tests all vertices once. -/
theorem same_core
    (hverts : p.a.within ⊓ p.b.within = q.a.within ⊓ q.b.within)
    (hdiag : ∀ v, p.a.d v + p.b.d v = q.a.d v + q.b.d v) :
    p.core = q.core := by
  have heq : p.a.d + p.b.d = q.a.d + q.b.d := LinearMap.ext hdiag
  rw [core, core, hverts, heq]

theorem common_le_of_top (h : p.a.g = ⊤) (hc : p.core = q.core) :
    p.b.g ≤ q.core := by
  rw [← hc, ← (p.opposite_top h).2]
  exact p.common_le

end Pair


section Rank

variable [FiniteDimensional K V]

private theorem plane_meet (s t : Submodule K V) (hd : finrank K V = 3)
    (hs : 2 ≤ finrank K s) (ht : 2 ≤ finrank K t) :
    1 ≤ finrank K (s ⊓ t : Submodule K V) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq s t
  have h' := Submodule.finrank_le (s ⊔ t)
  omega

private theorem triple_room (s t u e : Submodule K V)
    (hs : s ≤ e) (ht : t ≤ e) (hu : u ≤ e)
    (rs : 1 ≤ finrank K s) (rt : 1 ≤ finrank K t) (ru : 1 ≤ finrank K u)
    (hg : s ⊓ t ⊓ u = ⊥) :
    2 ≤ finrank K e := by
  by_contra h
  have he := Submodule.finrank_mono hs
  rw [Submodule.eq_of_le_of_finrank_le hs (by omega),
      Submodule.eq_of_le_of_finrank_le ht (by omega),
      Submodule.eq_of_le_of_finrank_le hu (by omega), inf_idem, inf_idem] at hg
  have h₀ := Submodule.finrank_eq_zero.mpr hg
  omega

omit [FiniteDimensional K V] in
/-- One pair of rational faces gives zero total discrepancy. In each other
pair the opposite face supplies its *whole* space of readings to the exterior. -/
theorem rational_pair_transfer (p q : Pair K V W)
    (hc : p.core = q.core) (h₀ : p.a.g = ⊤) (h₁ : p.b.g = ⊤) :
    q.a.g ≤ q.b.exterior := by
  have h : q.core = ⊤ := by
    rw [← hc, eq_top_iff, ← h₁, ← (p.opposite_top h₀).2]
    exact p.common_le
  simpa [h] using q.transfer

/-- In the two rational pairs plus two opposite nonterminal faces case
the primary lines from the last pair cannot coincide. -/
theorem opposite_nonterminal (p q r : Pair K V W)
    (hc : p.core = r.core) (h₀ : p.a.g = ⊤) (h₁ : p.b.g = ⊤)
    (h₂ : q.a.g = ⊤) (h₃ : q.b.g = ⊤)
    (ha : 1 ≤ finrank K r.a.g) (hb : 1 ≤ finrank K r.b.g)
    (hg : p.common ⊓ q.common ⊓ r.common = ⊥) :
    2 ≤ finrank K r.b.exterior := by
  have ha' := rational_pair_transfer p r hc h₀ h₁
  have hb' : r.b.g ≤ r.b.exterior := r.b.restrict
  have h : r.a.g ⊓ r.b.g = ⊥ := by
    simpa [Pair.common, h₀, h₁, h₂, h₃] using hg
  exact triple_room _ _ _ _ ha' hb' hb' ha hb hb (by rw [h, bot_inf_eq])

/-- Covers three rational faces at a vertex and also two rational faces
meeting a terminal pair.  In the first case the third opposite pair has
positive common rank by the third rational face. In the second it does so
by the plane intersection inequality. -/
theorem adjacent_rational (p q r : Pair K V W)
    (hc : p.core = q.core) (hc' : p.core = r.core)
    (hp : p.a.g = ⊤) (hq : q.a.g = ⊤)
    (ha : 1 ≤ finrank K p.b.g) (hb : 1 ≤ finrank K q.b.g)
    (hr : 1 ≤ finrank K r.common)
    (hg : p.common ⊓ q.common ⊓ r.common = ⊥) :
    2 ≤ finrank K p.b.exterior := by
  rw [(p.opposite_top hp).1]
  apply triple_room p.common q.common r.common _
  · exact p.common_le
  · rw [hc]; exact q.common_le
  · rw [hc']; exact r.common_le
  · rwa [(p.opposite_top hp).2]
  · rwa [(q.opposite_top hq).2]
  · exact hr
  · exact hg

/-- Two terminal faces each opposite a rational face give the last
nonterminal exterior a second reading, even if its opposite face is only
terminal. -/
theorem mixed_pair (p q r : Pair K V W) (hd : finrank K V = 3)
    (hc : p.core = r.core) (hc' : q.core = r.core)
    (hp : p.a.g = ⊤) (hq : q.a.g = ⊤)
    (ha : 2 ≤ finrank K p.b.g) (hb : 2 ≤ finrank K q.b.g)
    (ht : 2 ≤ finrank K r.a.g) (hu : 1 ≤ finrank K r.b.g)
    (hg : p.common ⊓ q.common ⊓ r.common = ⊥) :
    2 ≤ finrank K r.b.exterior := by
  let s := p.b.g ⊔ q.b.g
  have hs : s ≤ r.core := sup_le (p.common_le_of_top r hp hc)
    (q.common_le_of_top r hq hc')
  have he : s ⊓ r.a.g ≤ r.b.exterior :=
    le_trans (inf_le_inf_right _ hs) r.transfer
  have hs₁ : p.b.g ≤ s := le_sup_left
  have hs₂ : q.b.g ≤ s := le_sup_right
  have hs₃ := Submodule.finrank_mono hs₁
  by_cases h : 3 ≤ finrank K s
  · have he₁ := Submodule.finrank_mono he
    have he₂ := Submodule.finrank_le (s ⊔ r.a.g)
    have he₃ := Submodule.finrank_sup_add_finrank_inf_eq s r.a.g
    omega
  have he' : r.b.g ≤ r.b.exterior := r.b.restrict
  have hk := plane_meet s r.a.g hd (by omega) ht
  rw [(p.opposite_top hp).2, (q.opposite_top hq).2,
    Submodule.eq_of_le_of_finrank_le hs₁ (by omega),
    Submodule.eq_of_le_of_finrank_le hs₂ (by omega), inf_idem] at hg
  exact triple_room _ _ _ _ he he he' hk hk hu (by rw [inf_idem, inf_assoc]; exact hg)

/-- For one rational face and five terminal faces, either two independent
covectors work on the opposite exterior, or a common nonzero side reading
must be tested on its private center. -/
theorem one_rational (p q r : Pair K V W) (hd : finrank K V = 3)
    (hc : p.core = q.core) (hc' : p.core = r.core)
    (hp : p.a.g = ⊤)
    (ha : 2 ≤ finrank K q.a.g) (hb : 2 ≤ finrank K q.b.g)
    (ht : 2 ≤ finrank K r.a.g) (hu : 2 ≤ finrank K r.b.g) :
    2 ≤ finrank K p.b.exterior ∨
    (∃ h : V, h ≠ 0 ∧ h ∈ q.common ∧ h ∈ r.common ∧ h ∈ p.b.exterior) := by
  rw [(p.opposite_top hp).1]
  have hq : q.common ≤ p.core := hc.symm ▸ q.common_le
  have hr : r.common ≤ p.core := hc'.symm ▸ r.common_le
  have hq' : 1 ≤ finrank K q.common := plane_meet _ _ hd ha hb
  have hr' : 1 ≤ finrank K r.common := plane_meet _ _ hd ht hu
  by_cases h : 2 ≤ finrank K p.core
  · exact Or.inl h
  have hz : q.common ≠ ⊥ := fun e => by
    have hw := Submodule.finrank_eq_zero.mpr e
    omega
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  exact Or.inr ⟨v, hn, hv, (Submodule.eq_of_le_of_finrank_le hr (by omega)).symm ▸ hq hv, hq hv⟩

end Rank

section Populations

/-! A direct count for the opposite-face patterns.  The center sizes may
be the actual loads or any independently optimized loads.  No enumeration
over height coordinates is involved. -/

/-- Two faces of opposite orientation. The argument uses upper bounds on
the larger diagonal load (in each case one bound for both diagonals). -/
structure Column (v x : ℕ) where
  m : ℕ
  n : ℕ
  a : ℕ
  b : ℕ
  m18 : m ≤ 18
  n18 : n ≤ 18
  a9 : a ≤ 9
  b9 : b ≤ 9
  lineA : a + m ≤ x
  lineB : b + n ≤ x
  nineA : a = 9 → m ≤ 10
  nineB : b = 9 → n ≤ 10
  vertices : v ≤ 2 * (m + n)

namespace Column

variable {v x : ℕ} (p : Column v x)

def q := p.a + p.b

/-- Both faces are below the R threshold. -/
def light := p.a + p.m ≤ 20 ∧ p.b + p.n ≤ 20

/-- At most one R. -/
def notRR := p.a + p.m ≤ 20 ∨ p.b + p.n ≤ 20

/-- A marked U face in the second position. -/
def lastU := p.b + p.n ≤ 18 ∧ p.b ≤ 8

/-- Two U faces. -/
def bothU := p.a + p.m ≤ 18 ∧ p.lastU

theorem cap (hv : 43 ≤ v) : p.q ≤ 17 := by
  have := p.a9
  have := p.b9
  have := p.nineA
  have := p.nineB
  have := p.vertices
  unfold q
  omega

theorem seventeen (h : 17 ≤ p.q) (hv : 46 ≤ v) :
    p.a + p.m ≥ 21 ∧ p.b = 9 ∧ v ≤ 2*x + 4 ∨
    p.b + p.n ≥ 21 ∧ p.a = 9 ∧ v ≤ 2*x + 4 := by
  have := p.a9
  have := p.b9
  have := p.nineA
  have := p.nineB
  have := p.vertices
  have := p.lineA
  have := p.lineB
  unfold q at h
  omega

theorem small_cap (h : p.light) (hv : 46 ≤ v) : p.q ≤ 16 := by
  unfold light at h
  by_contra he
  have := p.seventeen (by omega) hv
  omega

theorem heavy_cap (ha : 21 ≤ p.a + p.m) (hb : 21 ≤ p.b + p.n) : p.q ≤ 16 := by
  have := p.a9
  have := p.b9
  have := p.nineA
  have := p.nineB
  unfold q
  omega

theorem light_sum (h : p.light) : 2*p.q + v ≤ 80 := by
  have := p.vertices
  unfold light at h
  unfold q
  omega

theorem notRR_sum (h : p.notRR) : 2*p.q + v ≤ 2*x + 40 := by
  have := p.vertices
  have := p.lineA
  have := p.lineB
  unfold notRR at h
  unfold q
  omega

theorem lastU_sum (h : p.lastU) : 2*p.q + v ≤ 2*x + 36 := by
  have := p.vertices
  have := p.lineA
  unfold lastU at h
  unfold q
  omega

theorem bothU_sum (h : p.bothU) : 2*p.q + v ≤ 72 := by
  have := p.vertices
  unfold bothU lastU at h
  unfold q
  omega

theorem tu_sum (ht : p.a + p.m ≤ 20) (hu : p.lastU) : 2*p.q + v ≤ 76 := by
  have := p.vertices
  unfold lastU at hu
  unfold q
  omega

end Column

variable {v x : ℕ} (p q r : Column v x)

/-- The three bands for the diagonal budget from the line and
middle-nine bounds. -/
def budget (N x : ℕ) : Prop :=
  (97 ≤ N ∧ x ≤ 24) ∨ (101 ≤ N ∧ x ≤ 25) ∨ (105 ≤ N ∧ x ≤ 26)

/-- At 97 vertices plus centers the vertex load is already at least 46. -/
theorem vertices_ge (h : 97 ≤ v + p.q + q.q + r.q) : 46 ≤ v := by
  have hx : 43 ≤ v := by
    have := p.a9
    have := p.b9
    have := q.a9
    have := q.b9
    have := r.a9
    have := r.b9
    unfold Column.q at h
    omega
  have := p.cap hx
  have := q.cap hx
  have := r.cap hx
  omega

/-- Two light pairs force the exceptional RT,TT,TT case, up to swapping
each pair.  All four light faces have diagonal-plus-center total ≥ 20
when both inequalities are saturated. -/
theorem two_light (h : 97 ≤ v + p.q + q.q + r.q) (hp : p.light) (hq : q.light) :
    v + p.q + q.q + r.q = 97 ∧ r.q = 17 ∧
    p.a + p.m = 20 ∧ p.b + p.n = 20 ∧ q.a + q.m = 20 ∧ q.b + q.n = 20 ∧
    ((21 ≤ r.a + r.m ∧ r.b = 9) ∨ (21 ≤ r.b + r.n ∧ r.a = 9)) := by
  have hv := vertices_ge p q r h
  have := p.vertices
  have := q.vertices
  have := r.cap (by omega)
  have h₁ : r.q = 17 := by
    have := p.light_sum hp
    have := q.light_sum hq
    omega
  have h₂ := r.seventeen h₁.ge hv
  unfold Column.light at hp hq
  unfold Column.q at *
  omega

/-- With a UU pair the two other pairs must be RR. -/
theorem opposite_UU (h : budget (v + p.q + q.q + r.q) x)
    (hp : p.bothU) (hq : q.notRR) : False := by
  unfold budget at h
  have hv := vertices_ge p q r (by omega)
  have hu := p.bothU_sum hp
  have hm := q.notRR_sum hq
  have hr := r.cap (by omega)
  have hh := r.seventeen (by omega) hv
  have hk := q.cap (by omega)
  omega

/-- For an RR pair and two pairs with a U face, 105 is impossible. -/
theorem rr_ru_ru (hx : x ≤ 26) (hp : 21 ≤ p.a + p.m) (hp' : 21 ≤ p.b + p.n)
    (hq : q.lastU) (hr : r.lastU) : v + p.q + q.q + r.q ≤ 104 := by
  have := p.heavy_cap hp hp'
  have := q.lastU_sum hq
  have := r.lastU_sum hr
  omega

/-- If a light pair and at most one R in a second pair occur, the total
cost is at most 103. -/
theorem light_mixed (hx : x ≤ 26) (hp : p.light) (hq : q.notRR) :
    v + p.q + q.q + r.q ≤ 103 := by
  by_contra he
  have hv := vertices_ge p q r (by omega)
  have := p.light_sum hp
  have := q.notRR_sum hq
  have := r.cap (by omega)
  omega

/-- The twelve diagonal inequalities in cube coordinates. The first faces
in all three columns meet at red vertex s.  The lone vertex not covered
by them is its antipode w. -/
structure Vertices {v x : ℕ} (p q r : Column v x) where
  s : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  w : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  total : v = s + a + b + c + w + i + j + k
  cap : s ≤ 9 ∧ a ≤ 9 ∧ b ≤ 9 ∧ c ≤ 9 ∧ w ≤ 9 ∧ i ≤ 9 ∧ j ≤ 9 ∧ k ≤ 9
  px : s + a ≤ p.m ∧ j + k ≤ p.m ∧ b + c ≤ p.n ∧ w + i ≤ p.n
  qy : s + b ≤ q.m ∧ i + k ≤ q.m ∧ a + c ≤ q.n ∧ w + j ≤ q.n
  rz : s + c ≤ r.m ∧ i + j ≤ r.m ∧ a + b ≤ r.n ∧ w + k ≤ r.n

/-- The borderline arrangement RT, RU, TU would have 52 vertex labels.
The two heavy faces adjacent to s force four loads of at least seven on
the remaining two diagonals, where only 26 places are available. -/
theorem exclude_rt_ru_tu (t : Vertices p q r)
    (h : budget (v + p.q + q.q + r.q) x)
    (hp : 21 ≤ p.a + p.m) (hq : 21 ≤ q.a + q.m)
    (hu : q.lastU) (ht : r.a + r.m ≤ 20) (hu' : r.lastU) : False := by
  have hv := vertices_ge p q r (by unfold budget at h; omega)
  have hpq := p.cap (by omega)
  have hqr := q.lastU_sum hu
  have hrt := r.tu_sum ht hu'
  have hx : x ≤ 24 ∧ p.q = 17 ∧ v + p.q + q.q + r.q = 97 := by
    unfold budget at h
    omega
  have hp' := p.seventeen hx.2.1.ge hv
  have hv' : v = 52 := by
    have := q.a9
    have := q.nineA
    unfold Column.lastU at hu
    unfold Column.q at *
    omega
  have hp'' : p.m ≤ 16 ∧ p.n ≤ 10 := by
    have := p.nineB
    have := p.lineA
    have := p.a9
    have := p.nineA
    unfold Column.q at *
    omega
  have hq'' : q.m ≤ 16 ∧ q.n ≤ 10 ∧ r.m + r.n ≤ 26 := by
    have := q.nineA
    have := q.a9
    have := q.lineA
    unfold Column.lastU at hu hu'
    unfold Column.q at *
    omega
  have := t.cap
  have := t.total
  have := t.px
  have := t.qy
  have := t.rz
  omega

/-- Three faces meeting at a vertex opposite three non-R faces, including
at least one U.  The inequality uses the location of their common vertex,
rather than optimizing the three columns separately. -/
theorem three_at_vertex (t : Vertices p q r) (hx : x ≤ 26)
    (hp : 21 ≤ p.a + p.m) (hq : 21 ≤ q.a + q.m) (hr : 21 ≤ r.a + r.m)
    (hp' : p.b + p.n ≤ 20) (hq' : q.b + q.n ≤ 20) (hu : r.lastU) :
    v + p.q + q.q + r.q ≤ 104 := by
  by_contra he
  have hv := vertices_ge p q r (by omega)
  have hpq := p.cap (by omega)
  have hqq := q.cap (by omega)
  have hrq := r.cap (by omega)
  have hr' := r.lastU_sum hu
  have hv₁ : v ≤ 62 := by
    have := p.notRR_sum (.inr hp')
    have := q.notRR_sum (.inr hq')
    omega
  have hR : p.a ≤ 8 ∧ q.a ≤ 8 ∧ r.a ≤ 8 := by
    have := p.a9
    have := p.nineA
    have := q.a9
    have := q.nineA
    have := r.a9
    have := r.nineA
    omega
  have hbig : 2 * v + p.b + q.b + 3 * r.b ≤ 148 := by
    have := t.cap
    have := t.total
    have := t.px
    have := t.qy
    have := t.rz
    unfold Column.lastU at hu
    omega
  have h₁ : 59 ≤ v := by
    have := p.b9
    have := q.b9
    unfold Column.q at he
    omega
  have h₂ : p.q ≤ 16 ∧ q.q ≤ 16 := by
    constructor
    · by_contra hh
      have := p.seventeen (by omega) hv
      omega
    · by_contra hh
      have := q.seventeen (by omega) hv
      omega
  have h₃ : p.b ≤ 8 ∧ q.b ≤ 8 := by
    have := p.nineB
    have := q.nineB
    have := p.b9
    have := q.b9
    have := p.vertices
    have := q.vertices
    have := p.m18
    have := q.m18
    omega
  unfold Column.q at *
  omega

/-- Orient each opposite pair with R before T before U.  Codes 0 through
5 mean RR, RT, RU, TT, TU, UU in that order. Only the numerical
implications of these classifications enter the count. -/
structure Mark {v x : ℕ} (p : Column v x) (i : ℕ) : Prop where
  valid : i ≤ 5
  firstR : i ≤ 2 ↔ 21 ≤ p.a + p.m
  secondR : i = 0 ↔ 21 ≤ p.b + p.n
  secondU : i = 2 ∨ 4 ≤ i → p.lastU
  firstU : i = 5 → p.a + p.m ≤ 18

variable {p q r} {i j k : ℕ}

theorem Mark.light (hp : Mark p i) (hi : 3 ≤ i) : p.light := by
  have := hp.firstR
  have := hp.secondR
  unfold Column.light
  omega

theorem Mark.notRR (hp : Mark p i) (hi : 1 ≤ i) : p.notRR := by
  have := hp.secondR
  unfold Column.notRR
  omega

/-- Number of T faces plus twice the number of U faces. -/
def cost (i : ℕ) : ℕ := if i < 3 then i else i - 1

/-- The twelve full-occupancy nonsimple rows in the cube population table. -/
abbrev rows (i j k : ℕ) : Prop :=
  (i = 0 ∧ j = 0 ∧ k = 5) ∨ (i = 0 ∧ j = 1 ∧ k = 4) ∨
  (i = 0 ∧ j = 2 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 3) ∨
  (i = 1 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 2) ∨
  (i = 2 ∧ j = 2 ∧ k = 2) ∨ (i = 1 ∧ j = 1 ∧ k = 3) ∨
  (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 2 ∧ j = 2 ∧ k = 3) ∨
  (i = 1 ∧ j = 1 ∧ k = 4) ∨ (i = 1 ∧ j = 3 ∧ k = 3)

private theorem small_rows : ∀ i j : Fin 3, ∀ k : Fin 5,
    i.val ≤ j.val → j.val ≤ k.val → 4 ≤ i.val + j.val + cost k.val →
    (k.val = 4 → j.val < 2) → rows i.val j.val k.val := by decide

/-- Numerical shape classification and the 104 bound for nonsimple marked
boards.  Here the orientation of the three axes is fixed by the supplied
ordering of the columns. No search over vertex loads or center choices is
needed.  Faces omitted from the marking still need a separate argument. -/
theorem nonsimple_rows (t : Vertices p q r)
    (h : budget (v + p.q + q.q + r.q) x)
    (hp : Mark p i) (hq : Mark q j) (hr : Mark r k)
    (hij : i ≤ j) (hjk : j ≤ k) (hn : 4 ≤ cost i + cost j + cost k) :
    rows i j k ∧ v + p.q + q.q + r.q ≤ 104 := by
  unfold cost at hn
  have hv := hr.valid
  have hx : x ≤ 26 := by unfold budget at h; omega
  have h97 : 97 ≤ v + p.q + q.q + r.q := by unfold budget at h; omega
  by_cases hj : 3 ≤ j
  · have hh := two_light q r p (by omega) (hq.light hj) (hr.light (by omega))
    obtain ⟨hh₁, _, hq₁, hq₂, hr₁, hr₂, hp₁⟩ := hh
    have h3 : j = 3 := by
      by_contra he
      have := (hq.secondU (.inr (by omega))).1
      omega
    have h4 : k = 3 := by
      by_contra he
      have := (hr.secondU (.inr (by omega))).1
      omega
    have h5 : i = 1 := by
      have := hp.firstR
      have := hp.secondR
      have := p.nineA
      have := p.nineB
      by_cases hu : i = 2
      · have := (hp.secondU (.inl hu)).2
        omega
      omega
    exact ⟨by rw [h3, h4, h5]; unfold rows; simp, by omega⟩
  by_cases hk : k = 5
  · have h5 : r.bothU := ⟨hr.firstU hk, hr.secondU (.inr (by omega))⟩
    have h0 : j = 0 := by
      by_contra he
      have hb : budget (v + r.q + q.q + p.q) x := by
        rwa [show v + r.q + q.q + p.q = v + p.q + q.q + r.q by omega]
      exact opposite_UU r q p hb h5 (hq.notRR (by omega))
    have := p.heavy_cap (hp.firstR.mp (by omega)) (hp.secondR.mp (by omega))
    have := q.heavy_cap (hq.firstR.mp (by omega)) (hq.secondR.mp h0)
    have := r.bothU_sum h5
    have := p.vertices
    have := p.m18
    have := p.n18
    exact ⟨Or.inl ⟨by omega, h0, hk⟩, by omega⟩
  rw [if_pos (show i < 3 by omega), if_pos (show j < 3 by omega)] at hn
  by_cases hkl : 3 ≤ k
  · rw [if_neg (show ¬ k < 3 by omega)] at hn
    have hij' : 1 ≤ j := by omega
    have hb := light_mixed r q p hx (hr.light hkl) (hq.notRR hij')
    have he : k = 4 → j < 2 := by
      intro he
      by_contra hu
      exact exclude_rt_ru_tu p q r t h (hp.firstR.mp (by omega))
        (hq.firstR.mp (by omega)) (hq.secondU (.inl (by omega)))
        (hr.light hkl).1 (hr.secondU (.inr (by omega)))
    exact ⟨small_rows ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ hij hjk (by
      change 4 ≤ i + j + cost k
      rw [cost, if_neg (show ¬ k < 3 by omega)]
      exact hn) he, by omega⟩
  rw [if_pos (show k < 3 by omega)] at hn
  have hu := hr.secondU (.inl (by omega))
  have ha := hp.firstR.mp (by omega)
  have hb := hq.firstR.mp (by omega)
  have hc := hr.firstR.mp (by omega)
  refine ⟨small_rows ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ hij hjk (by
    change 4 ≤ i + j + cost k
    rw [cost, if_pos (show k < 3 by omega)]
    exact hn) (by change k = 4 → j < 2; omega), ?_⟩
  by_cases hi : i = 0
  · exact rr_ru_ru p q r hx ha (hp.secondR.mp hi) (hq.secondU (.inl (by omega))) hu
  · have := hp.secondR
    have := hq.secondR
    exact three_at_vertex p q r t hx ha hb hc (by omega) (by omega) hu

end Populations

section Transfer

variable [FiniteDimensional K V]

/-- The covector constraints after transportation to a common rational
frame. The exceptional face opposite the sole R need not have such a
frame, and is handled instead by 'one_rational'. -/
structure Reading (p : Pair K V W) (i : ℕ) : Prop where
  heavy : i ≤ 2 → p.a.g = ⊤
  double : i = 0 → p.b.g = ⊤
  posA : 1 ≤ finrank K p.a.g
  posB : 1 ≤ finrank K p.b.g
  first : i ≤ 4 → 2 ≤ finrank K p.a.g
  second : i = 1 ∨ i = 3 → 2 ≤ finrank K p.b.g

/-- The extra room in a nonterminal exterior is measured in the rational
covector space. -/
def Room (p : Pair K V W) :=
  2 ≤ finrank K p.a.exterior ∧ 2 ≤ finrank K p.b.exterior

private theorem room_rr (p : Pair K V W) (h : Reading p 0) : Room p := by
  have ha : p.a.g ≤ p.a.exterior := p.a.restrict
  have hb : p.b.g ≤ p.b.exterior := p.b.restrict
  exact ⟨(h.first (by decide)).trans (Submodule.finrank_mono ha),
    (h.first (by decide)).trans (Submodule.finrank_mono
      (show p.a.g ≤ p.b.exterior by rw [h.heavy (by decide), ← h.double rfl]; exact hb))⟩

private theorem room_opp (p q : Pair K V W) {i : ℕ} (hc : p.core = q.core)
    (hp : Reading p 0) (hq : Reading q i) (hi : i ≤ 4) : Room q :=
  ⟨(hq.first hi).trans (Submodule.finrank_mono q.a.restrict),
   (hq.first hi).trans (Submodule.finrank_mono
     (rational_pair_transfer p q hc (hp.heavy (by decide)) (hp.double rfl)))⟩

private theorem room_top (p : Pair K V W) {i : ℕ} (hp : Reading p i)
    (hi : i ≤ 2) (he : 2 ≤ finrank K p.core) : Room p := by
  refine ⟨(hp.first (by omega)).trans (Submodule.finrank_mono p.a.restrict), ?_⟩
  rwa [(p.opposite_top (hp.heavy hi)).1]

private theorem split_rows {i j k : ℕ} (h : rows i j k) (hj : j ≤ 2) :
    (i = 0 ∧ (k ≤ 4 ∨ j = 0)) ∨
    (i ≤ 2 ∧ (k ≤ 2 ∨ k = 3 ∨ (i = 1 ∧ j = 1 ∧ k = 4))) := by
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> omega

/-- In every numerically possible nonsimple pattern with at least two
rational faces, all six exteriors have at least two independent readings
in the rational frame. This is the linear-algebraic conclusion needed by
the private-center argument. -/
theorem nonsimple_transport (p q r : Pair K V W) {i j k : ℕ}
    (hd : finrank K V = 3) (hc : p.core = q.core) (hc' : p.core = r.core)
    (hp : Reading p i) (hq : Reading q j) (hr : Reading r k)
    (h : rows i j k) (hj : j ≤ 2)
    (hg : p.common ⊓ q.common ⊓ r.common = ⊥) :
    Room p ∧ Room q ∧ Room r := by
  rcases split_rows h hj with ⟨rfl, hm⟩ | ⟨hi, hm⟩
  · refine ⟨room_rr p hp, room_opp p q hc hp hq (by omega), ?_⟩
    rcases hm with hk | rfl
    · exact room_opp p r hc' hp hr hk
    have ha := opposite_nonterminal p q r hc'
      (hp.heavy (by decide)) (hp.double rfl) (hq.heavy (by decide)) (hq.double rfl)
      hr.posA hr.posB hg
    have hb : 2 ≤ finrank K r.a.exterior := by
      let s : Pair K V W := ⟨r.b, r.a⟩
      have he : s.core = r.core := by
        change (r.b.within ⊓ r.a.within) ⊓ LinearMap.ker (r.b.d + r.a.d) = r.core
        rw [inf_comm r.b.within, add_comm r.b.d]
        rfl
      have hcommon : s.common = r.common := inf_comm _ _
      exact opposite_nonterminal p q s (hc'.trans he.symm)
        (hp.heavy (by decide)) (hp.double rfl) (hq.heavy (by decide)) (hq.double rfl)
        hr.posB hr.posA (by rwa [hcommon])
    exact ⟨hb, ha⟩
  have hpe := hp.heavy hi
  have hqe := hq.heavy hj
  have main : 2 ≤ finrank K p.core := by
    have he : 1 ≤ finrank K r.common ∨ i = 1 := by
      rcases hm with hk|hk|hk
      · exact .inl (by rw [(r.opposite_top (hr.heavy hk)).2]; exact hr.posB)
      · exact .inl (plane_meet _ _ hd (hr.first (by omega)) (hr.second (.inr hk)))
      · exact .inr hk.1
    rcases he with hh|hh
    · rw [← (p.opposite_top hpe).1]
      exact adjacent_rational p q r hc hc' hpe hqe hp.posB hq.posB hh hg
    exact (hp.second (.inl hh)).trans (Submodule.finrank_mono
      (p.common_le_of_top p hpe rfl))
  refine ⟨room_top p hp hi main, room_top q hq hj (hc ▸ main), ?_⟩
  rcases hm with hk|hk|⟨hi', hj', hk⟩
  · exact room_top r hr hk (hc' ▸ main)
  · exact ⟨(hr.first (by omega)).trans (Submodule.finrank_mono r.a.restrict),
            (hr.second (.inr hk)).trans (Submodule.finrank_mono r.b.restrict)⟩
  exact ⟨(hr.first (by omega)).trans (Submodule.finrank_mono r.a.restrict),
    mixed_pair p q r hd hc' (hc.symm.trans hc') hpe hqe
      (hp.second (.inl hi')) (hq.second (.inl hj')) (hr.first (by omega)) hr.posB hg⟩

end Transfer


section Missing

variable {v x : ℕ} (p q r : Column v x)

/-- Center capacities in the presence of middle-nine, summed with half
the larger diagonal. The parameter x is 24, 25 or 26. -/
theorem weighted (hx : 24 ≤ x) :
    p.m + 2*p.a ≤ x + 8 ∧ p.n + 2*p.b ≤ x + 8 := by
  have := p.nineA
  have := p.nineB
  have := p.a9
  have := p.b9
  have := p.lineA
  have := p.lineB
  omega

/-- Opposite vertices cannot both be absent. -/
theorem opposite_missing (t : Vertices p q r)
    (h : budget (v + p.q + q.q + r.q) x) (hx : 24 ≤ x)
    (hs : t.s = 0) (hw : t.w = 0) : False := by
  have := t.total
  have := t.px
  have := t.qy
  have := t.rz
  have := weighted p hx
  have := weighted q hx
  have := weighted r hx
  unfold budget Column.q at h
  omega

/-- Nor can two vertices of the same color be absent. Take the red
diagonal on the far face, and the four blue diagonals in the two other
directions. -/
theorem color_missing (t : Vertices p q r)
    (h : budget (v + p.q + q.q + r.q) x) (hx : 24 ≤ x)
    (hs : t.s = 0) (ha : t.a = 0) : False := by
  have := t.total
  have := t.px
  have := t.qy
  have := t.rz
  have := p.lineB
  have := p.a9
  have := weighted q hx
  have := weighted r hx
  unfold budget Column.q at h
  have hn : p.a = 9 := by omega
  have := p.nineA hn
  have := t.cap
  have := q.a9
  have := q.b9
  have := r.a9
  have := r.b9
  have hqa : q.a = 9 := by omega
  have hqb : q.b = 9 := by omega
  have := q.nineA hqa
  have := q.nineB hqb
  omega

/-- Numerical projection of a single face mark to its cost. Zero cost
also permits an omitted face. -/
def Rating (x m a k : ℕ) : Prop :=
  k ≤ 2 ∧ m + a ≤ x ∧ (k = 1 → m + a ≤ 20) ∧
    (k = 2 → m + a ≤ 18 ∧ a ≤ 8)

private theorem rating_cap {m a k : ℕ} (hx : 24 ≤ x) (hk : Rating x m a k) :
    m + a + 3*k ≤ x ∧ (k = 1 → m + a + 3*k < x) := by
  unfold Rating at hk
  omega

/-- Adjacent empty vertices omit the two incident faces. Nonsimplicity
would require cost at least four from the other faces. -/
theorem adjacent_missing (t : Vertices p q r)
    (h : budget (v + p.q + q.q + r.q) x) (hx : 24 ≤ x)
    (hs : t.s = 0) (hk : t.k = 0)
    {i j k l : ℕ} (hi : Rating x p.n p.b i) (hj : Rating x q.n q.b j)
    (hu : Rating x r.m r.a k) (hw : Rating x r.n r.b l)
    (hn : 4 ≤ i+j+k+l) : False := by
  have hv : 2*v ≤ 2*p.n + 2*q.n + r.m + r.n := by
    have := t.total
    have := t.px
    have := t.qy
    have := t.rz
    omega
  clear hs hk t
  have hN : 4*x < v + p.q + q.q + r.q := by unfold budget at h; omega
  clear h
  have := (rating_cap hx hi).1
  have := (rating_cap hx hj).1
  have := (rating_cap hx hu).1
  have := (rating_cap hx hw).1
  have := p.a9
  have := q.a9
  have := r.a9
  have := r.b9
  clear hi hj hu hw
  unfold Column.q at hN
  omega

private theorem mark_pair_cost {i j : ℕ} (hx : 24 ≤ x)
    (ha : Rating x p.m p.a i) (hb : Rating x p.n p.b j) :
    2*p.q + v + 6*(i+j) ≤ 4*x ∧
    (i+j = 1 ∨ i+j = 3 → 2*p.q + v + 6*(i+j) + 2 ≤ 4*x) := by
  have := rating_cap hx ha
  have := rating_cap hx hb
  have := p.vertices
  have := ha.1
  have := hb.1
  unfold Column.q
  omega

/-- With an empty center no nonsimple assignment is possible, including
when the other two opposite pairs have arbitrary occupied vertices. -/
theorem center_missing (h : budget (v + p.q + q.q + r.q) x) (hx : 24 ≤ x)
    (hp : p.a = 0)
    {i j k l m : ℕ} (hi : Rating x p.n p.b i)
    (hj : Rating x q.m q.a j) (hk : Rating x q.n q.b k)
    (hl : Rating x r.m r.a l) (hm : Rating x r.n r.b m)
    (hn : 4 ≤ i+j+k+l+m) : False := by
  have hN : 4*x < v + p.q + q.q + r.q := by unfold budget at h; omega
  clear h
  have hv := vertices_ge p q r (by omega)
  have hq := mark_pair_cost q hx hj hk
  have hr := mark_pair_cost r hx hl hm
  clear hj hk hl hm
  have hp' : p.q = p.b := by unfold Column.q; omega
  have := p.b9
  by_cases h : i ≤ 1
  · clear hi
    omega
  have h2 : i = 2 := by have := hi.1; omega
  have h2' := hi.2.2.2 h2
  clear hi
  have h₂ : 2*p.b + v ≤ 72 := by
    have := p.vertices
    have := p.m18
    omega
  have h₁ := q.cap (by omega)
  have h₃ := r.cap (by omega)
  omega

private theorem minimum_diagonal {m a : ℕ} (ha : a ≤ 9)
    (hn : a = 9 → m ≤ 10) (hs : a + m = 20) : 12 ≤ m := by
  omega

private theorem exceptional_half {u v w z : ℕ} (huv : u+v ≤ 16) (hwz : w+z ≤ 10)
    (huw : 12 ≤ u+w) (huz : 12 ≤ u+z) (hvw : 12 ≤ v+w) (hvz : 12 ≤ v+z) :
    7 ≤ u ∧ 7 ≤ v ∧ 4 ≤ w ∧ 4 ≤ z := by
  omega

/-- In RT, TT, TT the four vertices of R have at least seven labels
and those of the opposite face have at least four. -/
theorem exceptional_vertices (t : Vertices p q r)
    (h : budget (v + p.q + q.q + r.q) x)
    (hp : 21 ≤ p.a + p.m) (hq : q.light) (hr : r.light) :
    (7 ≤ t.s ∧ 7 ≤ t.a ∧ 4 ≤ t.b ∧ 4 ≤ t.c) ∧
    (7 ≤ t.j ∧ 7 ≤ t.k ∧ 4 ≤ t.w ∧ 4 ≤ t.i) := by
  obtain ⟨hN, hp', hq₁, hq₂, hr₁, hr₂, _⟩ := two_light q r p
    (by unfold budget at h; omega) hq hr
  have hpm : p.m ≤ 16 ∧ p.n ≤ 10 := by
    have := p.a9
    have := p.b9
    have := p.nineA
    have := p.nineB
    have := p.lineA
    have hx : x ≤ 24 := by unfold budget at h; omega
    unfold Column.q at hp'
    omega
  have hv : v = 2*(q.m + q.n) ∧ v = 2*(r.m + r.n) := by
    have := q.vertices
    have := r.vertices
    unfold Column.q at hN hp'
    omega
  have hq' : 12 ≤ t.s+t.b ∧ 12 ≤ t.i+t.k ∧ 12 ≤ t.a+t.c ∧ 12 ≤ t.w+t.j := by
    have := minimum_diagonal q.a9 q.nineA hq₁
    have := minimum_diagonal q.b9 q.nineB hq₂
    have := t.total
    have := t.qy
    omega
  have hr' : 12 ≤ t.s+t.c ∧ 12 ≤ t.i+t.j ∧ 12 ≤ t.a+t.b ∧ 12 ≤ t.w+t.k := by
    have := minimum_diagonal r.a9 r.nineA hr₁
    have := minimum_diagonal r.b9 r.nineB hr₂
    have := t.total
    have := t.rz
    omega
  have := t.px
  constructor
  · apply exceptional_half <;> omega
  · apply exceptional_half <;> omega

end Missing

end Zakharov.Six.Cube
