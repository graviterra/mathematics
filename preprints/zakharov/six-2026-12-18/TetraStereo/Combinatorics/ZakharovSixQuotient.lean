import Mathlib.Data.Nat.Basic

/-!
# Counts for a doubled-triangle quotient in dimensions three and four

These are the population arguments of quotient3.md and linear3.md. Side ranks,
the local nonbinary cap and geometric specialization are separate inputs.
The last two finite searches in linear3.md can be replaced by counting two
overlapping sets of edge planes and vertical lines.
-/

namespace Zakharov.Six.Quotient

/-- Three vertex loads and the loads of their opposite midpoints. -/
structure Triangle where
  a : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

namespace Triangle

variable (t : Triangle)

def mass := t.a + t.b + t.c + t.x + t.y + t.z
def A := t.b + t.c + t.x
def B := t.a + t.c + t.y
def C := t.a + t.b + t.z

/-- A translated large triangle in a section of type T. Use the two
planes through the first small site. Each contains a collinear triple
through its other small site. The sum of the two plane loads and the
two triple loads is at least 62. -/
theorem translated {u v w : ℕ} {m l : Triangle}
    (small : 10 ≤ u + v + w) (other : 34 ≤ m.mass + l.mass)
    (edge : m.A ≤ 9 ∧ l.A ≤ 9) (site : m.x ≤ 4 ∧ l.x ≤ 4)
    (lines : v + m.z + l.z ≤ 9 ∧ w + m.y + l.y ≤ 9) :
    21 ≤ u + w + m.B + l.B ∨ 21 ≤ u + v + m.C + l.C := by
  unfold A at edge
  unfold mass at other
  unfold B C
  omega

/-- In three aligned doubled triangles, summing the edge planes counts
every vertex twice. The three vertical midpoint lines cost at most 27,
so at total 44 the planes count at least 61. -/
theorem aligned {s m l : Triangle} (total : 44 ≤ s.mass + m.mass + l.mass)
    (lines : s.x + m.x + l.x ≤ 9 ∧ s.y + m.y + l.y ≤ 9 ∧ s.z + m.z + l.z ≤ 9) :
    21 ≤ s.A + m.A + l.A ∨ 21 ≤ s.B + m.B + l.B ∨ 21 ≤ s.C + m.C + l.C := by
  unfold mass at total
  unfold A B C
  omega

/-- Outer counts on the specified quotient. The common lower bounds
on L(6) and L(5) and the strict counterexample inequality are used only
through the first two inequalities. -/
structure Caps (X Y : ℕ) : Prop where
  dim4 : 2 * X ≤ Y
  dim5 : 2 * Y < t.mass
  sites : t.a < t.x ∧ t.b < t.y ∧ t.c < t.z
  mids : t.x ≤ X ∧ t.y ≤ X ∧ t.z ≤ X
  edges : t.A ≤ Y ∧ t.B ≤ Y ∧ t.C ≤ Y

variable {t} {X Y : ℕ}

theorem Caps.complements (h : t.Caps X Y) (hn : 106 ≤ t.mass) :
    54 ≤ t.a + t.y + t.z ∧ 54 ≤ t.b + t.z + t.x ∧ 54 ≤ t.c + t.x + t.y ∧
    28 ≤ t.a + t.y ∧ 28 ≤ t.b + t.z ∧ 28 ≤ t.c + t.x ∧
    28 ≤ t.a + t.z ∧ 28 ≤ t.b + t.x ∧ 28 ≤ t.c + t.y := by
  obtain ⟨h4, h5, _, hm, he⟩ := h
  unfold A B C at he
  unfold mass at hn h5
  omega

theorem Caps.extremes (h : t.Caps X Y) (hn : 106 ≤ t.mass) (hz : t.z ≤ 18) :
    10 ≤ t.a ∧ 10 ≤ t.b ∧ t.c ≤ 17 := by
  have := h.complements hn
  have := h.sites
  omega

/-- The rank-three case with two nonterminal sides. If a side exceeds
the nonbinary bound, its binary split puts at most nine labels in
each of the two layers of the common corner. -/
theorem Caps.two_low (h : t.Caps X Y) (hy : t.y ≤ 18) (hz : t.z ≤ 18)
    (splitB : 51 ≤ t.B → t.a ≤ 18) (splitC : 51 ≤ t.C → t.a ≤ 18) : t.mass ≤ 107 := by
  obtain ⟨h4, h5, _, hm, he⟩ := h
  unfold A B C at he
  unfold B at splitB
  unfold C at splitC
  unfold mass at h5 ⊢
  omega

/-- If C is the only nonterminal side, and both other ranks are four
or one of them is four opposite a small intersection, C is above both
the nonbinary and the rational-layer thresholds. -/
theorem Caps.single_low (h : t.Caps X Y) (hn : 108 ≤ t.mass)
    (hz : t.z ≤ 18) (hy : t.y ≤ 20) (hx : t.x ≤ 20 ∨ t.c ≤ 9) :
    51 ≤ t.C ∧ X + 21 ≤ t.C := by
  obtain ⟨h4, h5, hs, hm, _⟩ := h
  unfold C
  unfold mass at hn h5
  omega

/-- In the complementary rank-three case, two layers of at most 18
cannot cover C. If B has rank four, a layer of at most 18 forces a
second layer of at least 21. -/
theorem Caps.binary_low (h : t.Caps X Y) (hn : 108 ≤ t.mass) (hz : t.z ≤ 18) :
    37 ≤ t.C ∧ (t.y ≤ 20 → 39 ≤ t.C) := by
  obtain ⟨h4, h5, hs, hm, _⟩ := h
  unfold C
  unfold mass at hn h5
  omega

/-- Inputs for a nonterminal side through the common corner of two
nonterminal sides. The binary clause needs the middle-nine bound only
when both halves carry nine middle labels. The cuts clause uses the
classification of large nonbinary sides after excluding a second
triangle quotient. -/
structure Side (common other mid : ℕ) : Prop where
  mid_le : mid ≤ 18
  binary : 51 ≤ common + other + mid →
    common ≤ 18 ∧ (mid = 18 → common + other + mid ≤ 38)
  cuts : 48 ≤ common + other + mid → 24 ≤ t.x → 18 ≤ common →
    (other ≤ 12 ∨ other ≤ 13 ∧ mid ≤ 17 ∧ common + other + mid ≤ 48) ∧ other + mid ≤ 30

theorem Caps.pair_range (h : t.Caps X Y) (hn : 106 ≤ t.mass)
    (hB : t.Side t.a t.c t.y) (hC : t.Side t.a t.b t.z) :
    t.mass ≤ 108 ∧ X ≤ 26 ∧ 18 ≤ t.a ∧ t.a ≤ 20 ∧ 24 ≤ t.x ∧
    48 ≤ t.B ∧ t.B ≤ 50 ∧ 48 ≤ t.C ∧ t.C ≤ 50 := by
  have hbc := h.complements hn
  have hy := hB.mid_le
  have hz := hC.mid_le
  have hs : t.B ≤ 50 ∧ t.C ≤ 50 := by
    have hb := hB.binary
    have hc := hC.binary
    unfold B C
    omega
  obtain ⟨h4, h5, _, hm, he⟩ := h
  unfold B C at hs ⊢
  unfold mass at hn h5 ⊢
  have ha : 2 * t.a + 71 ≥ t.a + t.b + t.c + t.x + t.y + t.z := by
    unfold A at he
    omega
  have hb : t.a + t.b + t.c + t.x + t.y + t.z + t.a ≤ 100 + t.x := by omega
  clear hbc he
  have hlim : t.a + t.b + t.c + t.x + t.y + t.z ≤ 108 := by omega
  have hX : X ≤ 26 := by omega
  omega

/-- Exact population profile in the two-nonterminal case at rank four. -/
theorem Caps.pair_profile (h : t.Caps X Y) (hn : 106 ≤ t.mass)
    (hB : t.Side t.a t.c t.y) (hC : t.Side t.a t.b t.z) :
    t.mass = 106 ∧ t.a = 20 ∧ t.b = 12 ∧ t.c = 12 ∧
    t.x = 26 ∧ t.y = 18 ∧ t.z = 18 ∧ t.B = 50 ∧ t.C = 50 := by
  obtain ⟨_, hx, ha, ha', hx', hb, hb', hc, hc'⟩ := h.pair_range hn hB hC
  have hbb := hB.cuts hb hx' ha
  have hcc := hC.cuts hc hx' ha
  have hy := hB.mid_le
  have hz := hC.mid_le
  have := h.mids
  unfold B at hb hb' ⊢
  unfold C at hc hc' ⊢
  unfold mass at hn ⊢
  omega

/-- A plane in a 12,18,20 side which supplies a rational edge of size
at least five. The inputs count the three families with repetition.
At total at least 64 one plane has at least 22. -/
theorem heavy_plane {p q r u v w : ℕ}
    (ht : 64 ≤ p + q + r) (hp : p ≤ u + 17) (hq : q ≤ v + 17)
    (hr : r ≤ w + 17) :
    (22 ≤ p ∧ 5 ≤ u) ∨ (22 ≤ q ∧ 5 ≤ v) ∨ (22 ≤ r ∧ 5 ≤ w) := by omega

/-- Single nonterminal side C. Two rational sides meet in a small
corner. Four distinct middle supports on a T side force a full
sixteen-label middle. -/
theorem Caps.four_supports (h : t.Caps X Y) (hn : 106 ≤ t.mass)
    (hc : t.c ≤ 9) (hz : t.z ≤ 16) (ht : t.a ≤ 12 ∨ t.b ≤ 12) :
    45 ≤ t.C ∧ t.z = 16 ∧ (t.a = 12 ∨ t.b = 12) := by
  have := h.complements hn
  obtain ⟨h4, h5, _, hm, he⟩ := h
  unfold C
  unfold mass at hn h5
  omega

/-- Single nonterminal side C. Both terminal sides have rank four. -/
theorem Caps.ranks44 (h : t.Caps X Y) (hn : 106 ≤ t.mass)
    (hx : t.x ≤ 20) (hy : t.y ≤ 20) (hz : t.z ≤ 18) :
    49 ≤ t.C ∧ 16 ≤ t.a ∧ 16 ≤ t.b ∧ 14 ≤ t.c ∧ X + 23 ≤ t.C := by
  have := h.complements hn
  obtain ⟨h4, h5, hs, _, _⟩ := h
  unfold C
  unfold mass at hn h5
  omega

/-- Single nonterminal side C. The terminal sides have ranks five and
four. At the boundary weight 44 only the triple 10,18,16 occurs. -/
theorem Caps.ranks54 (h : t.Caps X Y) (hn : 106 ≤ t.mass)
    (hy : t.y ≤ 20) (hz : t.z ≤ 18) :
    28 ≤ t.b + t.z ∧ 34 ≤ t.a + t.z ∧ 10 ≤ t.b ∧ 16 ≤ t.a ∧
    (t.c ≤ 9 → 51 ≤ t.C ∧ X + 25 ≤ t.C) ∧
    ((t.C = 44 ∧ t.b = 10 ∧ t.z = 18 ∧ t.a = 16) ∨ 45 ≤ t.C) := by
  have := h.complements hn
  obtain ⟨h4, h5, _, hm, he⟩ := h
  unfold C
  unfold mass at hn h5
  omega


/-- Local three-site theorem, with the middle argument in geometric order. -/
def Triple (a d c : ℕ) : Prop :=
  a + d + c ≤ 8 ∨ (a = 1 ∧ d = 4 ∧ c = 4) ∨
    (a = 3 ∧ d = 3 ∧ c = 3) ∨ (a = 4 ∧ d = 4 ∧ c = 1)

structure Middle : Prop where
  mid : t.x ≤ 4 ∧ t.y ≤ 4 ∧ t.z ≤ 4
  vertex : t.a ≤ 4 ∧ t.b ≤ 4 ∧ t.c ≤ 4
  lines : Triple t.b t.x t.c ∧ Triple t.a t.y t.c ∧ Triple t.a t.z t.b

private theorem mid_large {a b c x y z : ℕ}
    (hm : 18 ≤ a + b + c + x + y + z)
    (hc : x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 4 ∧ a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4)
    (h : Triple b x c ∧ Triple a y c ∧ Triple a z b) : 3 ≤ x := by
  unfold Triple at h
  omega

theorem Middle.mids (h : t.Middle) (hm : 18 ≤ t.mass) :
    3 ≤ t.x ∧ 3 ≤ t.y ∧ 3 ≤ t.z := by
  obtain ⟨⟨x,y,z⟩, ⟨a,b,c⟩, ⟨lx,ly,lz⟩⟩ := h
  unfold mass at hm
  refine ⟨mid_large hm ⟨x,y,z,a,b,c⟩ ⟨lx,ly,lz⟩, ?_, ?_⟩
  · have lb : Triple t.b t.z t.a := by unfold Triple at lz ⊢; omega
    exact mid_large (by omega) ⟨y,x,z,b,a,c⟩ ⟨ly,lx,lb⟩
  · have lb : Triple t.c t.x t.b := by unfold Triple at lx ⊢; omega
    have lc : Triple t.c t.y t.a := by unfold Triple at ly ⊢; omega
    exact mid_large (by omega) ⟨z,x,y,c,a,b⟩ ⟨lz,lb,lc⟩

/-- A small triangle of mass twelve has four at each of its three
sites. The three-site test along each of the nine distinct segments
through the middle controls the entire boundary of the large triangle. -/
theorem typeT (h : t.Middle) (hm : 18 ≤ t.mass)
    {a b c x₁ x₂ y₁ y₂ z₁ z₂ d : ℕ}
    (sites : a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4)
    (corners : Triple 4 t.a a ∧ Triple 4 t.b b ∧ Triple 4 t.c c)
    (rim : Triple 4 t.x x₁ ∧ Triple 4 t.x x₂ ∧
      Triple 4 t.y y₁ ∧ Triple 4 t.y y₂ ∧ Triple 4 t.z z₁ ∧ Triple 4 t.z z₂) :
    a + b + c + x₁ + x₂ + y₁ + y₂ + z₁ + z₂ + d ≤ 19 := by
  have les {q r : ℕ} (hl : Triple 4 q r) (hh : 3 ≤ q) : r ≤ 1 := by
    unfold Triple at hl
    omega
  obtain ⟨x,y,z⟩ := h.mids hm
  obtain ⟨hx,hx',hy,hy',hz,hz'⟩ := rim
  have hbound : x₁ + x₂ + y₁ + y₂ + z₁ + z₂ ≤ 6 := by
    have := les hx x
    have := les hx' x
    have := les hy y
    have := les hy' y
    have := les hz z
    have := les hz' z
    omega
  have hcorners : a + b + c ≤ 9 := by
    have := h.mid
    unfold mass at hm
    unfold Triple at corners
    omega
  omega

/-- Incidences of a 1,2,3 cut, in order of increasing numerator sums.
The last load is the large triangle's centroid. Its three corners and
six edge sites are each on a segment from a small vertex through a
middle site. -/
def Cut (small middle large : ℕ) : Prop :=
  ∃ (m : Triangle) (u v w a b c x₁ x₂ y₁ y₂ z₁ z₂ d : ℕ),
    m.Middle ∧ u ≤ 4 ∧ v ≤ 4 ∧ w ≤ 4 ∧
    (a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4) ∧
    (Triple u m.a a ∧ Triple v m.b b ∧ Triple w m.c c) ∧
    (Triple v m.x x₁ ∧ Triple w m.x x₂ ∧
     Triple u m.y y₁ ∧ Triple w m.y y₂ ∧ Triple u m.z z₁ ∧ Triple v m.z z₂) ∧
    u + v + w = small ∧ m.mass = middle ∧
    a + b + c + x₁ + x₂ + y₁ + y₂ + z₁ + z₂ + d = large

theorem no_cut : ¬ Cut 12 18 20 := by
  rintro ⟨m,u,v,w,a,b,c,x₁,x₂,y₁,y₂,z₁,z₂,d,h,hu,hv,hw,hs,hc,hr,e,f,g⟩
  have eu : u = 4 := by omega
  have ev : v = 4 := by omega
  have ew : w = 4 := by omega
  rw [eu,ev,ew] at hc hr
  have := typeT h (le_of_eq f.symm) hs hc hr
  omega

/-- Rank-four quotient with two nonterminal sides. The only geometric
cut needed beyond the numerical side bounds is on B when B exceeds
48, the common corner has at least 18 and A has a large middle.
No specialization of the edge planes is needed in this branch. -/
theorem Caps.pair_le (h : t.Caps X Y) (hB : t.Side t.a t.c t.y)
    (hC : t.Side t.a t.b t.z)
    (ht : 49 ≤ t.B → 18 ≤ t.a → 24 ≤ t.x → Cut t.c t.y t.a) :
    t.mass ≤ 105 := by
  apply Nat.le_of_not_gt
  intro hn
  obtain ⟨_,ha,_,hc,hx,hy,_,hb,_⟩ := h.pair_profile hn hB hC
  have hcut := ht (by omega) (by omega) (by omega)
  rw [ha,hc,hy] at hcut
  exact no_cut hcut

end Triangle
end Zakharov.Six.Quotient
