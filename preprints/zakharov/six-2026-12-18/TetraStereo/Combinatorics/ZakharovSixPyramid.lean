import Mathlib.Data.Nat.Basic

/-!
# Loads on the doubled triangle and the pyramid

These are the numerical reductions in `spatial10.md` and `pyramid3.md` under
the local site, edge, middle-nine and straddled-line restrictions used there.
The geometric implication from admissibility to those restrictions, and the
specialization of the remaining cases, are separate steps.
-/

namespace Zakharov.Six.Pyramid

/-- Vertices x,y,z and the corresponding opposite midpoints p,q,r. -/
@[ext] structure Middle where
  x : ℕ
  y : ℕ
  z : ℕ
  p : ℕ
  q : ℕ
  r : ℕ

namespace Middle

variable (m : Middle)

def mass := m.x + m.y + m.z + m.p + m.q + m.r
def first := m.y + m.p + m.z
def second := m.x + m.q + m.z
def third := m.x + m.r + m.y

/-- Local caps in the three-height case. -/
structure Caps : Prop where
  vertices : m.x ≤ 9 ∧ m.y ≤ 9 ∧ m.z ≤ 9
  midpoints : m.p ≤ 9 ∧ m.q ≤ 9 ∧ m.r ≤ 9
  edges : m.first ≤ 26 ∧ m.second ≤ 26 ∧ m.third ≤ 26
  nine : (m.p = 9 → m.first ≤ 19) ∧ (m.q = 9 → m.second ≤ 19) ∧
    (m.r = 9 → m.third ≤ 19)

variable {m}

/-- With at least 44 labels the sum of the three edges is at least 61. -/
theorem heavy (h : m.Caps) (hn : 44 ≤ m.mass) :
    21 ≤ m.first ∨ 21 ≤ m.second ∨ 21 ≤ m.third := by
  have := h.midpoints
  unfold mass at hn
  unfold first second third
  omega

/-- The two midpoints complementary to a weak edge cannot both be full. -/
private theorem complementary (h : m.Caps) (hn : 44 ≤ m.mass) (hw : m.first ≤ 18) :
    m.x = 9 ∧ m.q + m.r = 17 ∧ m.mass = 44 ∧ m.first = 18 := by
  have := h.vertices
  have := h.midpoints
  have hnine := h.nine
  unfold mass at *
  unfold second third at hnine
  unfold first at *
  omega

/-- Number the weak edge first, with its smaller endpoint first. This is
the complete six-site enumeration. The three rows give edge loads
(18,26,19), (18,25,19), (18,26,18), respectively. -/
theorem weak_rows (h : m.Caps) (hn : 44 ≤ m.mass) (hw : m.first ≤ 18)
    (ho : m.y ≤ m.z) :
    m = ⟨9, 1, 9, 8, 8, 9⟩ ∨ m = ⟨9, 1, 8, 9, 8, 9⟩ ∨ m = ⟨9, 0, 9, 9, 8, 9⟩ := by
  obtain ⟨hx, hqr, _, he⟩ := complementary h hn hw
  have := h.vertices
  have := h.midpoints
  have hnine := h.nine
  unfold first at he
  unfold first second third at hnine
  have hq : m.q = 8 := by omega
  have hr : m.r = 9 := by omega
  have hy := hnine.2.2 hr
  by_cases hz : m.y = 0
  · right; right
    apply Middle.ext <;> dsimp <;> omega
  by_cases hp : m.p = 8
  · left
    apply Middle.ext <;> dsimp <;> omega
  · right; left
    apply Middle.ext <;> dsimp <;> omega

/-- All three edges are large enough for the terminality test. -/
theorem nineteen (h : m.Caps) (hn : 45 ≤ m.mass) :
    19 ≤ m.first ∧ 19 ≤ m.second ∧ 19 ≤ m.third := by
  have := h.vertices
  have := h.midpoints
  have hnine := h.nine
  unfold mass at hn
  unfold first second third at *
  omega

/-- The stricter bounds needed for common coordinates. At least two vertices
carry five or more labels. -/
theorem large (h : m.Caps) (hn : 46 ≤ m.mass) :
    (m.p ≤ 8 ∧ m.q ≤ 8 ∧ m.r ≤ 8) ∧
    (21 ≤ m.first ∧ 21 ≤ m.second ∧ 21 ≤ m.third) ∧
    (4 ≤ m.x ∧ 4 ≤ m.y ∧ 4 ≤ m.z) ∧
    ((5 ≤ m.x ∧ 5 ≤ m.y) ∨ (5 ≤ m.x ∧ 5 ≤ m.z) ∨ (5 ≤ m.y ∧ 5 ≤ m.z)) := by
  have := h.vertices
  have := h.midpoints
  have hnine := h.nine
  unfold mass at hn
  unfold first second third at hnine
  have less : m.p ≤ 8 ∧ m.q ≤ 8 ∧ m.r ≤ 8 := by omega
  clear hnine
  unfold first second third
  omega

theorem upper (h : m.Caps) : m.mass ≤ 51 := by
  by_cases hn : 46 ≤ m.mass
  · have := (large h hn).1
    have := h.vertices
    unfold mass
    omega
  · omega

end Middle

/-- Let the first coordinate vary as x and write (y,z) for the others.
A supporting form at the interior grid position (2,1,1) is
a(y-1) + b(z-1). The entries are the vertex load at x and three nonvertex loads on each
edge, in order from y to z, x to z, x to y, respectively. -/
structure Support (x p q r u v w l m n : ℕ) : Prop where
  separation : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (0 < x → 0 ≤ -a-b) ∧
    (0 < p → 0 ≤ 2*a) ∧ (0 < q → 0 ≤ a+b) ∧ (0 < r → 0 ≤ 2*b) ∧
    (0 < u → 0 ≤ -a) ∧ (0 < v → 0 ≤ b-a) ∧ (0 < w → 0 ≤ 2*b-a) ∧
    (0 < l → 0 ≤ -b) ∧ (0 < m → 0 ≤ a-b) ∧ (0 < n → 0 ≤ 2*a-b)

/-- The boundary half-plane test without enumeration of normals. At mass
26 every edge needs at least eight labels off the other two edges. -/
theorem half_plane {x y z p q r u v w l m n : ℕ}
    (he : y+p+q+r+z ≤ 9 ∧ x+u+v+w+z ≤ 9 ∧ x+l+m+n+y ≤ 9)
    (hp : p ≤ 4 ∧ q ≤ 4 ∧ r ≤ 4 ∧ v ≤ 4 ∧ w ≤ 4 ∧ m ≤ 4 ∧ n ≤ 4)
    (hs : Support x p q r u v w l m n) :
    x+y+z+p+q+r+u+v+w+l+m+n ≤ 25 := by
  apply Nat.le_of_not_gt
  intro h
  have h₁ : 8 ≤ p+q+r := by omega
  have h₂ : 8 ≤ u+v+w := by omega
  have h₃ : 8 ≤ l+m+n := by omega
  obtain ⟨a, b, hn, hx, ha, hb, hc, hd, hf, hg, hi, hj, hk⟩ := hs.separation
  have hab : 0 ≤ a+b := by omega
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  omega

/-- Aggregate ground counts. The first four are masses of the four types
4eᵢ, 3eᵢ+eⱼ, 2eⱼ+2eₖ and 1+eᵢ. E and T are the respective sums on the
three edges and on the three lines of coordinate one. -/
structure Ground where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

namespace Ground

variable (g : Ground)

def boundary := g.a + g.b + g.c
def mass := g.boundary + g.d
def E := 2*g.a + g.b + g.c
def T := g.b + 2*g.d

/-- The three lines of coordinate one are assumed straddled and capped at
eighteen. These bounds apply after the boundary rank reduction. -/
structure Caps : Prop where
  midpoints : g.c ≤ 12
  edges : g.E ≤ 27
  lines : g.T ≤ 54

variable {g}

/-- In the large case the three-line inequalities have just one unit
of total slack. -/
theorem tight (h : g.Caps) (hn : 46 ≤ g.mass) :
    g.mass = 46 ∧ 11 ≤ g.c ∧ 26 ≤ g.E ∧ 53 ≤ g.T ∧ 19 + g.a ≤ g.d := by
  obtain ⟨hc, he, ht⟩ := h
  unfold mass boundary at *
  unfold E T at *
  omega

/-- At mass 46 no supporting cut xᵢ ≤ 2 is possible. Here s is the sum of
bⱼᵢ and bₖᵢ, d is the load at dᵢ. The cut would force the total on the
two incident edges to be at most a+s+8. -/
theorem no_cut (h : g.Caps) (hn : 46 ≤ g.mass) {s d : ℕ}
    (hd : d ≤ 9) (ht : g.d + s ≤ 18 + d) :
    g.a + s + 8 + 9 < g.E := by
  obtain ⟨_, _, he, _, hl⟩ := tight h hn
  omega

/-- If all interior loads cost at most eight, the b-sites cannot be confined
to a single edge. The first extra bound sums the two other edges with
common vertex load x. The two remaining b-sites lie on distinct T-lines. -/
theorem two_edges (h : g.Caps) (hn : 46 ≤ g.mass) {x : ℕ}
    (hx : x ≤ 4) (hd : g.d ≤ 24)
    (hb : g.d = 24 → g.b ≤ 2 + 2) :
    g.a + x + 8 + 9 < g.E := by
  obtain ⟨_, _, he, _, hl⟩ := tight h hn
  have := h.midpoints
  unfold mass boundary at hn
  omega

end Ground

/-- Equality on the three parallel lines when a cut xᵢ ≤ 2 is present. -/
theorem cut {A E T c d c' : ℕ} (hm : 44 ≤ A) (hs : A = E + T + (c+d+c'))
    (he : E ≤ 9) (ht : T ≤ 18) (hc : c ≤ 4) (hd : d ≤ 9) (hc' : c' ≤ 4) :
    A = 44 ∧ E = 9 ∧ T = 18 ∧ d = 9 ∧ c = 4 ∧ c' = 4 := by omega

/-- With the first edge absent the two remaining edges meet at a vertex
of load x. Here u,v denote the loads bⱼᵢ,bₖᵢ and w the sum bᵢⱼ+bᵢₖ. -/
theorem missing_edge {E x u v w c d d₁ : ℕ}
    (hm : 44 ≤ E + d) (hd : d ≤ 27) (hi : d ≤ d₁ + 18)
    (he : E + x ≤ 18) (hs : E = x + u + v + w + c) (hc : c ≤ 8)
    (hu : u ≤ 4) (hv : v ≤ 4) (ht : d + d₁ + w ≤ 36) :
    26 ≤ d ∧ w ≤ 2 ∧ x ≤ 1 ∧ 6 ≤ u+v ∧ 0 < u ∧ 0 < v := by omega

/-- At or above the proposed threshold, a weak edge can occur only at the
exact mass 105. Choose it first and put its smaller endpoint first. -/
theorem weak_at_105 {m : Middle} {A h : ℕ} (hc : m.Caps)
    (hn : 105 ≤ A + m.mass + h) (ha : A ≤ 52) (hh : h ≤ 9)
    (hw : m.first ≤ 18) (ho : m.y ≤ m.z) :
    A = 52 ∧ h = 9 ∧ m.mass = 44 ∧
    ((m = ⟨9, 1, 9, 8, 8, 9⟩ ∧ m.first = 18 ∧ m.second = 26 ∧ m.third = 19) ∨
     (m = ⟨9, 1, 8, 9, 8, 9⟩ ∧ m.first = 18 ∧ m.second = 25 ∧ m.third = 19) ∨
     (m = ⟨9, 0, 9, 9, 8, 9⟩ ∧ m.first = 18 ∧ m.second = 26 ∧ m.third = 18)) := by
  have hl : 44 ≤ m.mass := by omega
  have he := (Middle.complementary hc hl hw).2.2.1
  refine ⟨by omega, by omega, he, ?_⟩
  rcases Middle.weak_rows hc hl hw ho with rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)

/-- Numerical split for all tables, with no choice of ordering. On the
small-middle side the ground is large enough to apply the local bound 50.
On the other side every middle edge reaches the rationality threshold. -/
theorem split_at_105 {m : Middle} {A h : ℕ} (hc : m.Caps)
    (hn : 105 ≤ A + m.mass + h) (ha : A ≤ 52) (hh : h ≤ 9) :
    45 ≤ A ∧ 44 ≤ m.mass ∧
    (21 ≤ m.first ∨ 21 ≤ m.second ∨ 21 ≤ m.third) ∧
    ((m.mass = 44 ∧ A = 52 ∧ h = 9) ∨
     (m.mass = 45 ∧ 51 ≤ A ∧ 19 ≤ m.first ∧ 19 ≤ m.second ∧ 19 ≤ m.third) ∨
     (46 ≤ m.mass ∧ 21 ≤ m.first ∧ 21 ≤ m.second ∧ 21 ≤ m.third)) := by
  have hu := Middle.upper hc
  have hl : 44 ≤ m.mass := by omega
  refine ⟨by omega, hl, Middle.heavy hc hl, ?_⟩
  by_cases hm : 46 ≤ m.mass
  · exact .inr (.inr ⟨hm, (Middle.large hc hm).2.1⟩)
  by_cases he : m.mass = 45
  · exact .inr (.inl ⟨he, by omega, Middle.nineteen hc (by omega)⟩)
  · left; omega

/-- A consequence of the sharper six-site bound for the nonterminal ground.
With all three T-lines capped, the only masses above 104 are 105 and 106. -/
theorem tight_pyramid {m : Middle} {g : Ground} {h : ℕ} (hc : m.Caps)
    (hg : g.Caps) (hh : h ≤ 9) (hn : 105 ≤ g.mass + m.mass + h) :
    (g.mass = 45 ∧ m.mass = 51 ∧ h = 9) ∨
    (g.mass = 46 ∧ 11 ≤ g.c ∧ 26 ≤ g.E ∧
      ((m.mass = 50 ∧ h = 9) ∨ (m.mass = 51 ∧ (h = 8 ∨ h = 9)))) := by
  have hu := Middle.upper hc
  by_cases ha : 46 ≤ g.mass
  · have := Ground.tight hg ha
    right; omega
  · left; omega

/-- The bound of 51 for the middle makes the lower bound for the ground
45, even at total 105. This removes the missing-site, missing-edge and
vertical-cut alternatives of the numerical argument. Each clause applies at
any coordinate after relabeling. In the second clause the T-line estimate
is needed only when the corresponding edge is absent. -/
theorem interior_reduction {m : Middle} {A h E d : ℕ} (hc : m.Caps)
    (hn : 105 ≤ A + m.mass + h) (hh : h ≤ 9)
    (hs : A = E + d) (he : E ≤ 26) (hd : d ≤ 27) :
    19 ≤ d ∧
    (∀ x u v w c d₁ : ℕ, d ≤ d₁ + 18 → E + x ≤ 18 →
      E = x + u + v + w + c → c ≤ 8 → u ≤ 4 → v ≤ 4 → d + d₁ + w ≤ 36 → False) ∧
    (∀ L T c d₁ c' : ℕ, L ≤ 9 → T ≤ 18 → c ≤ 4 → d₁ ≤ 9 → c' ≤ 4 →
      L + T + (c+d₁+c') < A) := by
  have hu := Middle.upper hc
  have ha : 45 ≤ A := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro x u v w c d₁ hi hx hE hC hu hv ht
    omega
  · intro L T c d₁ c' hL hT hC hD hC'
    omega

namespace Binary

/-! ## A binary layer on the exceptional ground

The consequences of both finite searches in the "A ground line" subsection
of `pyramid3.md` follow from a few equality cases. One need not generate or
compare lists of possible layers. -/

/-- The three-site test, including the permitted saturated triples. -/
def Three (a b c : ℕ) : Prop :=
  a+b+c ≤ 8 ∨ (a = 1 ∧ b = 4 ∧ c = 4) ∨ (a = 3 ∧ b = 3 ∧ c = 3) ∨
    (a = 4 ∧ b = 4 ∧ c = 1)

private def profiles : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,1,4,4), (0,3,3,3), (0,4,4,1), (1,2,2,4), (1,3,3,2),
   (1,4,1,3), (2,1,4,2), (2,2,2,3), (3,0,3,3)]

/-- The four-site test including reversals. -/
def Four (a b c d : ℕ) : Prop :=
  a+b+c+d ≤ 8 ∨ (a,b,c,d) ∈ profiles ∨ (d,c,b,a) ∈ profiles

variable {a b c d : ℕ}

private theorem Three.bound (h : Three a b c) : a+b+c ≤ 9 := by unfold Three at h; omega

private theorem Three.left (h : Three a b c) (hx : 7 ≤ b+c) :
    a ≤ 1 := by unfold Three at h; omega

private theorem Three.right (h : Three a b c) (hx : 7 ≤ a+b) :
    c ≤ 1 := by unfold Three at h; omega

private theorem Three.right_four (h : Three a b c) (hc : c = 4) (hb : 2 ≤ b) :
    a ≤ 2 := by unfold Three at h; omega

private theorem Three.left_two (h : Three a b c) (ha : a = 2) :
    (b = 4 → c ≤ 2) ∧ (b = 3 → c ≤ 3) := by unfold Three at h; omega

private theorem Four.bound (h : Four a b c d) : a+b+c+d ≤ 9 := by
  simp only [Four, profiles, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  omega

private theorem Four.short_ends (h : Four a b c d)
    (he : a+b+c+d = 9) (hb : b ≤ 1) (hd : d ≤ 1) :
    b = 1 ∧ c = 4 ∧ d = 1 := by
  simp only [Four, profiles, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  omega

private theorem Four.last_zero (h : Four a b c d)
    (he : a+b+c+d = 9) (hd : d = 0) : b = 4 ∨ (b = 3 ∧ c = 3) := by
  simp only [Four, profiles, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  omega

private theorem Four.first_zero (h : Four a b c d)
    (he : 7 ≤ c+d) (hb : 1 ≤ b ∨ 8 ≤ c+d) : a = 0 := by
  simp only [Four, profiles, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  omega

/-- The ordered positions are 013,022,112,121,130,211,220,310,004,103,202,301,400. -/
structure Layer where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  m : ℕ

namespace Layer

variable (p : Layer)

def front := p.a + p.b + p.c + p.d + p.e + p.f + p.g + p.h
def edge := p.i + p.j + p.k + p.l + p.m
def offEdge := p.e + p.g + p.h

/-- The nine line tests, masses and the site caps used in the count.
Unused point caps and the test on (i,a,b) are retained for clarity. -/
structure Valid : Prop where
  points : p.a ≤ 4 ∧ p.b ≤ 4 ∧ p.c ≤ 4 ∧ p.d ≤ 4 ∧ p.e ≤ 4 ∧ p.f ≤ 4 ∧
    p.g ≤ 4 ∧ p.h ≤ 4 ∧ p.i ≤ 1 ∧ p.j ≤ 4 ∧ p.k ≤ 4 ∧ p.l ≤ 4 ∧ p.m ≤ 1
  total : p.front + p.edge = 26
  outer : p.offEdge + p.m ≤ 9
  cde : Three p.c p.d p.e
  acfh : Four p.a p.c p.f p.h
  bdg : Three p.b p.d p.g
  egh : Three p.e p.g p.h
  bck : Three p.b p.c p.k
  kfg : Three p.k p.f p.g
  jcde : Four p.j p.c p.d p.e
  lfd : Three p.l p.f p.d
  iab : Three p.i p.a p.b

variable {p}

theorem front_bound (h : p.Valid) : p.front ≤ 22 := by
  have := h.points
  have := h.acfh.bound
  have := h.bdg.bound
  unfold front
  omega

/-- When a+c+f+h reaches nine and both adjacent pairs are heavy, the
four-entry line forces f=4. This leaves at most one label each at k and l. -/
private theorem tight_four (h : p.Valid) (hs : p.a+p.c+p.f+p.h = 9)
    (hd : 7 ≤ p.d+p.e) (hg : 7 ≤ p.e+p.g) :
    p.edge ≤ 4 ∧ (p.edge = 4 → p.i = 1 ∧ p.m = 1) ∧ p.h = 1 := by
  have hc := h.cde.left hd
  have hh := h.egh.right hg
  obtain ⟨ec, ef, eh⟩ := h.acfh.short_ends hs hc hh
  have hj := h.jcde.first_zero hd (.inl (by omega))
  have := h.points
  have hk := h.kfg.left (by omega)
  have hl := h.lfd.left (by omega)
  unfold edge
  omega

/-- With b at most one and at least 21 labels up front, the first eight
entries contribute exactly 21 and i must be occupied. -/
theorem low_b (h : p.Valid) (hb : p.b ≤ 1) (hs : 21 ≤ p.front) :
    p.front = 21 ∧ p.b = 1 ∧ p.i = 1 := by
  have hp := h.points
  have ht := h.total
  have hf := h.acfh.bound
  have hm := h.outer
  unfold front at hs ht ⊢
  unfold offEdge at hm
  have hd : 7 ≤ p.d+p.e := by omega
  have hg : 7 ≤ p.e+p.g := by omega
  by_cases he : p.a+p.c+p.f+p.h = 9
  · have := tight_four h he hd hg
    omega
  have h₁ : p.d = 4 ∧ p.e = 4 ∧ p.g = 4 := by omega
  have hj := h.jcde.first_zero hd (.inr (by omega))
  have hc := h.cde.left hd
  have hh := h.egh.right hg
  have h₂ : 2 ≤ p.f := by omega
  unfold edge at ht
  by_cases h₃ : 3 ≤ p.f
  · have hk := h.kfg.left (by omega)
    have hl := h.lfd.left (by omega)
    omega
  · have hk := h.kfg.right_four h₁.2.2 h₂
    have hl := h.lfd.right_four h₁.1 h₂
    omega

/-- The saturated case of the 22 bound. -/
theorem high_front (h : p.Valid) (hs : p.front = 22) :
    3 ≤ p.b ∧ (p.b = 3 → p.i = 1) := by
  have hp := h.points
  have ht := h.total
  have hf := h.acfh.bound
  have hm := h.bdg.bound
  have hl : 2 ≤ p.b := by
    apply Nat.le_of_not_gt
    intro hb
    have := low_b h (by omega) (by omega)
    omega
  unfold front at hs ht
  have he : p.a+p.c+p.f+p.h = 9 := by omega
  have hr := h.bdg
  unfold Three at hr
  refine ⟨by omega, ?_⟩
  intro hb
  exact ((tight_four h he (by omega) (by omega)).2.1 (by omega)).1

/-- The comparison of the two 26-label layers uses only the combined
caps at b and i. Even dropping the other four combined point tests, the
combined E₂ edge violates the cap nine. -/
theorem pair_obstruction {q : Layer} (hp : p.Valid) (hq : q.Valid)
    (hb : p.b + q.b ≤ 4) (hi : p.i + q.i ≤ 1) :
    10 ≤ p.edge + q.edge := by
  have h₁ := front_bound hp
  have h₂ := front_bound hq
  have h₃ := hp.total
  have h₄ := hq.total
  apply Nat.le_of_not_gt
  intro hs
  have h₅ : 21 ≤ p.front := by omega
  have h₆ : 21 ≤ q.front := by omega
  by_cases he : p.front = 22
  · have hd := high_front hp he
    have := low_b hq (by omega) h₆
    omega
  · have hd := high_front hq (by omega)
    have := low_b hp (by omega) h₅
    omega

/-- In the small-b case the E₂ contribution is at least five and at
least three labels lie on E₃ outside E₂. -/
theorem contacts (h : p.Valid) (hb : p.b ≤ 2) (he : p.edge ≤ 9) :
    5 ≤ p.edge ∧ 3 ≤ p.offEdge := by
  have ht := h.total
  have hp := h.points
  have hf := h.acfh.bound
  constructor
  · have := front_bound h
    by_cases hs : p.front = 22
    · have := high_front h hs
      omega
    · omega
  apply Nat.le_of_not_gt
  intro hm
  unfold front edge at ht
  unfold edge at he
  unfold offEdge at hm
  have ha : p.a+p.c+p.f+p.h = 9 := by omega
  have hd : p.d = 4 := by omega
  have h₂ : p.b = 2 := by omega
  have hj := h.jcde.bound
  rcases h.acfh.last_zero ha (by omega) with hc | ⟨hc, h₃⟩
  · have hk := (h.bck.left_two h₂).1 hc
    have hl := h.lfd
    unfold Three at hl
    omega
  · have hk := (h.bck.left_two h₂).2 hc
    have hl := h.lfd.left (by omega)
    omega

/-- All the population conclusions used for the exceptional binary ground.
The small-b case keeps both layers in contact with the two known edges. -/
theorem exceptional_ground {q : Layer} (hp : p.Valid) (hq : q.Valid)
    (hb : p.b + q.b ≤ 4) (hi : p.i + q.i ≤ 1)
    (he : p.edge ≤ 9) (hf : q.edge ≤ 9) :
    10 ≤ p.edge + q.edge ∧
    (3 ≤ p.b + q.b ∨
      (5 ≤ p.edge ∧ 3 ≤ p.offEdge) ∧ (5 ≤ q.edge ∧ 3 ≤ q.offEdge)) := by
  refine ⟨pair_obstruction hp hq hb hi, ?_⟩
  by_cases h : 3 ≤ p.b + q.b
  · exact .inl h
  · exact .inr ⟨contacts hp (by omega) he, contacts hq (by omega) hf⟩

end Layer

end Binary

end Zakharov.Six.Pyramid
