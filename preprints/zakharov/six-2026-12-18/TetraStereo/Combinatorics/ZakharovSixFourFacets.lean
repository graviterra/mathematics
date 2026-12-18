import TetraStereo.Combinatorics.ZakharovSixEscape

/-!
# Counting four active facets of the integral simplex

The label counts depend on five nonnegative coordinates of sum four.
Repeated labels at a site are allowed. The hypotheses record the local
site caps and the line and hexagon obstructions on the first four facets.
No activity or reading condition is needed on the fifth facet.

See `docs/papers/zakharov-descent/quartet-cycle.md` for the geometric
derivation of these local hypotheses.
-/

namespace Zakharov.Six.SimplexFour

/-- The three opposite pairs and two triangles partition the same
six sites. The cell endpoints here are sums before division by the
lengths of the cycles. -/
structure Cell where
  p : ℤ
  q : ℤ
  r : ℤ
  p' : ℤ
  q' : ℤ
  r' : ℤ
  a : ℤ
  b : ℤ
  a' : ℤ
  b' : ℤ
  low : p + q + r = a + b
  high : p' + q' + r' = a' + b'
  pairs : 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ p' ≤ 2 ∧ q' ≤ 2 ∧ r' ≤ 2
  triangles : 0 ≤ a ∧ 0 ≤ b ∧ a' ≤ 3 ∧ b' ≤ 3
  doubles : 3 ≤ a' + b' - (a + b)

/-- Three doubles suffice for a triangle and a pair to attain the
same endpoint. Only the combined width is needed. -/
theorem Cell.common_endpoint (c : Cell) :
    ((c.a = 0 ∨ c.b = 0) ∧ (c.p = 0 ∨ c.q = 0 ∨ c.r = 0)) ∨
    ((c.a' = 3 ∨ c.b' = 3) ∧ (c.p' = 2 ∨ c.q' = 2 ∨ c.r' = 2)) := by
  have := c.low
  have := c.high
  have := c.pairs
  have := c.triangles
  have := c.doubles
  omega

/-- The fifth entry plays a distinguished role. -/
abbrev Site := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Loads := Site → ℕ

/-- A vanishing coordinate among the first four. -/
def activeZero (s : Site) : Prop :=
  s.1 = 0 ∨ s.2.1 = 0 ∨ s.2.2.1 = 0 ∨ s.2.2.2.1 = 0

instance (s : Site) : Decidable (activeZero s) := by unfold activeZero; infer_instance

/-- The tested three-point progressions include a single skipped site. -/
def Line (a b c : Site) : Prop :=
  a ≠ c ∧ activeZero (a+c) ∧
  (a+c = b+b ∨ a+a+c = b+b+b ∨ a+c+c = b+b+b)

instance (a b c : Site) : Decidable (Line a b c) := by unfold Line; infer_instance

/-- A hexagon with a common mean for opposite pairs and directed triangles. -/
def Hex (o a b c d e f : Site) : Prop :=
  [a,b,c,d,e,f].Nodup ∧ activeZero o ∧ a+d = o+o ∧ b+e = o+o ∧
  c+f = o+o ∧ a+b+c = o+o+o ∧ d+e+f = o+o+o

instance (o a b c d e f : Site) : Decidable (Hex o a b c d e f) := by
  unfold Hex
  letI := List.nodupDecidable [a,b,c,d,e,f]
  infer_instance

/-- An occupied site contributes one to the incidence counts. -/
def occ (w : Loads) (s : Site) : ℕ := min (w s) 1

theorem occ_le (w : Loads) (s : Site) : occ w s ≤ 1 := Nat.min_le_right _ _

structure LocalRules (w : Loads) : Prop where
  line : ∀ a b c, Line a b c → occ w a + occ w b + occ w c ≤ 2
  hex : ∀ o a b c d e f, Hex o a b c d e f →
    occ w a + occ w b + occ w c + occ w d + occ w e + occ w f ≤ 5

/-- The three corners are i,j,k. The first side runs i,a,d,j,
the second j,b,e,k, and the third k,c,f,i. -/
structure Section (o i j k a b c d e f : Site) : Prop where
  ab : Line i a d ∧ Line a d j ∧ Line i a j ∧ Line i d j
  bc : Line j b e ∧ Line b e k ∧ Line j b k ∧ Line j e k
  ca : Line k c f ∧ Line c f i ∧ Line k c i ∧ Line k f i
  opposite : Line a o e ∧ Line b o f ∧ Line c o d
  cycle : Hex o a b c e f d

private theorem side {w : Loads} (r : LocalRules w) {i a e j : Site}
    (l : Line i a e ∧ Line a e j ∧ Line i a j ∧ Line i e j) :
    occ w i + occ w a + occ w e + occ w j ≤ 2 := by
  have := r.line _ _ _ l.1
  have := r.line _ _ _ l.2.1
  have := r.line _ _ _ l.2.2.1
  have := r.line _ _ _ l.2.2.2
  omega

theorem section_bound {w : Loads} (r : LocalRules w)
    {o i j k a b c d e f : Site} (s : Section o i j k a b c d e f) :
    occ w a + occ w b + occ w c + occ w d + occ w e + occ w f +
      occ w i + occ w j + occ w k + occ w o ≤ 5 ∧
    occ w a + occ w b + occ w c + occ w d + occ w e + occ w f + 2 * occ w o ≤ 5 := by
  have := side r s.ab
  have := side r s.bc
  have := side r s.ca
  have := r.line _ _ _ s.opposite.1
  have := r.line _ _ _ s.opposite.2.1
  have := r.line _ _ _ s.opposite.2.2
  have := r.hex _ _ _ _ _ _ _ s.cycle
  have := occ_le w o
  by_cases h : occ w o = 0 <;> constructor <;> omega

/-- The seven inventory classes. T, F and C have positive fifth
coordinate. D is the private center of the untested fifth facet. -/
def T : List Site :=
  [(1,1,0,0,2), (1,0,1,0,2), (0,1,1,0,2), (1,0,0,1,2),
   (0,1,0,1,2), (0,0,1,1,2)]

def F : List Site :=
  [(2,1,0,0,1), (1,2,0,0,1), (2,0,1,0,1), (0,2,1,0,1),
   (1,0,2,0,1), (0,1,2,0,1), (2,0,0,1,1), (0,2,0,1,1),
   (0,0,2,1,1), (1,0,0,2,1), (0,1,0,2,1), (0,0,1,2,1)]

def C : List Site :=
  [(1,1,1,0,1), (1,1,0,1,1), (1,0,1,1,1), (0,1,1,1,1)]

def G : List Site :=
  [(2,1,1,0,0), (1,2,1,0,0), (1,1,2,0,0), (2,1,0,1,0),
   (1,2,0,1,0), (2,0,1,1,0), (0,2,1,1,0), (1,0,2,1,0),
   (0,1,2,1,0), (1,1,0,2,0), (1,0,1,2,0), (0,1,1,2,0)]

def A : List Site :=
  [(3,1,0,0,0), (1,3,0,0,0), (3,0,1,0,0), (0,3,1,0,0),
   (1,0,3,0,0), (0,1,3,0,0), (3,0,0,1,0), (0,3,0,1,0),
   (0,0,3,1,0), (1,0,0,3,0), (0,1,0,3,0), (0,0,1,3,0)]

def B : List Site :=
  [(2,2,0,0,0), (2,0,2,0,0), (0,2,2,0,0), (2,0,0,2,0),
   (0,2,0,2,0), (0,0,2,2,0)]

def D : List Site :=
  [(1,1,1,1,0)]

def count (w : Loads) (s : List Site) : ℕ := (s.map (occ w)).sum

private theorem chart_bound {w : Loads} (r : LocalRules w) (t : ℕ → ℕ → ℕ → Site)
    (s : Section (t 1 1 1) (t 3 0 0) (t 0 3 0) (t 0 0 3)
      (t 2 1 0) (t 0 2 1) (t 1 0 2) (t 1 2 0) (t 0 1 2) (t 2 0 1)) :
    occ w (t 2 1 0) + occ w (t 0 2 1) + occ w (t 1 0 2) +
      occ w (t 1 2 0) + occ w (t 0 1 2) + occ w (t 2 0 1) +
      occ w (t 3 0 0) + occ w (t 0 3 0) + occ w (t 0 0 3) + occ w (t 1 1 1) ≤ 5 ∧
    occ w (t 2 1 0) + occ w (t 0 2 1) + occ w (t 1 0 2) +
      occ w (t 1 2 0) + occ w (t 0 1 2) + occ w (t 2 0 1) + 2 * occ w (t 1 1 1) ≤ 5 :=
  section_bound r s

local notation "cert" => (⟨by decide, by decide, by decide, by decide, by decide⟩)

variable {w : Loads}

/-- On the four sections with fifth coordinate one, no corner is
counted. Each F site occurs twice, each center contributes twice. -/
theorem LocalRules.slice (r : LocalRules w) : count w F + count w C ≤ 10 := by
  have h04 := (chart_bound r (fun x y z => (0,x,y,z,1)) cert).2
  have h14 := (chart_bound r (fun x y z => (x,0,y,z,1)) cert).2
  have h24 := (chart_bound r (fun x y z => (x,y,0,z,1)) cert).2
  have h34 := (chart_bound r (fun x y z => (x,y,z,0,1)) cert).2
  simp only [count, F, C, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have bounds := (Nat.add_le_add (Nat.add_le_add h04 h14)
      (Nat.add_le_add h24 h34))
  clear h04 h14 h24 h34
  omega

/-- The full incidence sum over sixteen sections of the four facets. -/
theorem LocalRules.incidence (r : LocalRules w) :
    4 * (count w T + count w F + count w C) + 2 * (count w G + count w A) +
      count w C ≤ 80 := by
  have h01 := (chart_bound r (fun x y z => (0,1,x,y,z)) cert).1
  have h02 := (chart_bound r (fun x y z => (0,x,1,y,z)) cert).1
  have h03 := (chart_bound r (fun x y z => (0,x,y,1,z)) cert).1
  have h04 := (chart_bound r (fun x y z => (0,x,y,z,1)) cert).2
  have h10 := (chart_bound r (fun x y z => (1,0,x,y,z)) cert).1
  have h12 := (chart_bound r (fun x y z => (x,0,1,y,z)) cert).1
  have h13 := (chart_bound r (fun x y z => (x,0,y,1,z)) cert).1
  have h14 := (chart_bound r (fun x y z => (x,0,y,z,1)) cert).2
  have h20 := (chart_bound r (fun x y z => (1,x,0,y,z)) cert).1
  have h21 := (chart_bound r (fun x y z => (x,1,0,y,z)) cert).1
  have h23 := (chart_bound r (fun x y z => (x,y,0,1,z)) cert).1
  have h24 := (chart_bound r (fun x y z => (x,y,0,z,1)) cert).2
  have h30 := (chart_bound r (fun x y z => (1,x,y,0,z)) cert).1
  have h31 := (chart_bound r (fun x y z => (x,1,y,0,z)) cert).1
  have h32 := (chart_bound r (fun x y z => (x,y,1,0,z)) cert).1
  have h34 := (chart_bound r (fun x y z => (x,y,z,0,1)) cert).2
  simp only [count, T, F, C, G, A, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have bounds := Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add h01 h02) (Nat.add_le_add h03 h04))
      (Nat.add_le_add (Nat.add_le_add h10 h12) (Nat.add_le_add h13 h14)))
    (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add h20 h21) (Nat.add_le_add h23 h24))
      (Nat.add_le_add (Nat.add_le_add h30 h31) (Nat.add_le_add h32 h34)))
  clear h01 h02 h03 h04 h10 h12 h13 h14 h20 h21 h23 h24 h30 h31 h32 h34
  omega

/-- Sum the twelve midpoint tests on pairs of adjacent edges.
This saves four G positions for each increase in B above three. -/
theorem LocalRules.pairs (r : LocalRules w) :
    count w G + 4 * count w B ≤ 24 := by
  have h1 := r.line (2,2,0,0,0) (2,1,1,0,0) (2,0,2,0,0) (by decide)
  have h2 := r.line (2,2,0,0,0) (1,2,1,0,0) (0,2,2,0,0) (by decide)
  have h3 := r.line (2,0,2,0,0) (1,1,2,0,0) (0,2,2,0,0) (by decide)
  have h4 := r.line (2,2,0,0,0) (2,1,0,1,0) (2,0,0,2,0) (by decide)
  have h5 := r.line (2,2,0,0,0) (1,2,0,1,0) (0,2,0,2,0) (by decide)
  have h6 := r.line (2,0,2,0,0) (2,0,1,1,0) (2,0,0,2,0) (by decide)
  have h7 := r.line (0,2,2,0,0) (0,2,1,1,0) (0,2,0,2,0) (by decide)
  have h8 := r.line (2,0,2,0,0) (1,0,2,1,0) (0,0,2,2,0) (by decide)
  have h9 := r.line (0,2,2,0,0) (0,1,2,1,0) (0,0,2,2,0) (by decide)
  have h10 := r.line (2,0,0,2,0) (1,1,0,2,0) (0,2,0,2,0) (by decide)
  have h11 := r.line (2,0,0,2,0) (1,0,1,2,0) (0,0,2,2,0) (by decide)
  have h12 := r.line (0,2,0,2,0) (0,1,1,2,0) (0,0,2,2,0) (by decide)
  simp only [count, G, B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have bounds := Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add h1 (Nat.add_le_add h2 h3))
      (Nat.add_le_add h4 (Nat.add_le_add h5 h6)))
    (Nat.add_le_add
      (Nat.add_le_add h7 (Nat.add_le_add h8 h9))
      (Nat.add_le_add h10 (Nat.add_le_add h11 h12)))
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  omega

/-- This version applies even when one of the centers is missing. -/
theorem LocalRules.centers (r : LocalRules w) :
    count w G + 2 * count w T + 3 * count w C ≤ 24 := by
  have h1 := r.line (0,1,1,0,2) (1,1,1,0,1) (2,1,1,0,0) (by decide)
  have h2 := r.line (1,0,1,0,2) (1,1,1,0,1) (1,2,1,0,0) (by decide)
  have h3 := r.line (1,1,0,0,2) (1,1,1,0,1) (1,1,2,0,0) (by decide)
  have h4 := r.line (0,1,0,1,2) (1,1,0,1,1) (2,1,0,1,0) (by decide)
  have h5 := r.line (1,0,0,1,2) (1,1,0,1,1) (1,2,0,1,0) (by decide)
  have h6 := r.line (0,0,1,1,2) (1,0,1,1,1) (2,0,1,1,0) (by decide)
  have h7 := r.line (0,0,1,1,2) (0,1,1,1,1) (0,2,1,1,0) (by decide)
  have h8 := r.line (1,0,0,1,2) (1,0,1,1,1) (1,0,2,1,0) (by decide)
  have h9 := r.line (0,1,0,1,2) (0,1,1,1,1) (0,1,2,1,0) (by decide)
  have h10 := r.line (1,1,0,0,2) (1,1,0,1,1) (1,1,0,2,0) (by decide)
  have h11 := r.line (1,0,1,0,2) (1,0,1,1,1) (1,0,1,2,0) (by decide)
  have h12 := r.line (0,1,1,0,2) (0,1,1,1,1) (0,1,1,2,0) (by decide)
  simp only [count, G, T, C, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have bounds := Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add h1 (Nat.add_le_add h2 h3))
      (Nat.add_le_add h4 (Nat.add_le_add h5 h6)))
    (Nat.add_le_add
      (Nat.add_le_add h7 (Nat.add_le_add h8 h9))
      (Nat.add_le_add h10 (Nat.add_le_add h11 h12)))
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  omega

/-- Membership in two or more of the first four facets. -/
def shared (s : Site) : Prop :=
  min s.1 1 + min s.2.1 1 + min s.2.2.1 1 + min s.2.2.2.1 1 ≤ 2

instance (s : Site) : Decidable (shared s) := by unfold shared; infer_instance

structure Caps (w : Loads) : Prop where
  all : ∀ s, w s ≤ 4
  joint : ∀ s, shared s → w s ≤ 3

def mass (w : Loads) (s : List Site) : ℕ := (s.map w).sum
def outside (w : Loads) : ℕ := mass w T + mass w F + mass w C
def fifth (w : Loads) : ℕ := mass w G + mass w A + mass w B + mass w D
def total (w : Loads) : ℕ := outside w + fifth w

theorem count_le (w : Loads) (s : List Site) : count w s ≤ s.length := by
  induction s with
  | nil => simp [count]
  | cons a s ih =>
    change occ w a + count w s ≤ s.length + 1
    have := occ_le w a
    omega

theorem mass_le {k : ℕ} {s : List Site} (h : ∀ x ∈ s, w x ≤ k) :
    mass w s ≤ k * count w s := by
  induction s with
  | nil => simp [count, mass]
  | cons a s ih =>
    change w a + mass w s ≤ k * (occ w a + count w s)
    rw [mul_add]
    refine Nat.add_le_add ?_ (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases Nat.eq_zero_or_pos (w a) with ha | ha
    · simp [occ, ha]
    · simpa only [occ, min_eq_right (show 1 ≤ w a from ha), mul_one] using h a List.mem_cons_self

theorem Caps.mass_joint (h : Caps w) (s : List Site) (hs : ∀ x ∈ s, shared x) :
    mass w s ≤ 3 * count w s :=
  mass_le fun x hx => h.joint x (hs x hx)

theorem Caps.mass_all (h : Caps w) (s : List Site) : mass w s ≤ 4 * count w s :=
  mass_le fun x _ => h.all x

/-- From coordinate tests and label bounds to the numeric cutoff.
There are no hypotheses on aggregate section or midpoint counts. -/
theorem LocalRules.cutoff (r : LocalRules w) (h : Caps w)
    (he : total w < 2 * outside w) : total w ≤ 96 := by
  have t : count w T ≤ 6 := count_le w T
  have c : count w C ≤ 4 := count_le w C
  have b : count w B ≤ 6 := count_le w B
  refine four_facets he ?_ ?_ ⟨t, c, b⟩ r.slice r.incidence ?_ ?_
  · have := h.mass_joint T (by decide)
    have := h.mass_joint F (by decide)
    have := h.mass_all C
    unfold outside
    omega
  · have d : count w D ≤ 1 := count_le w D
    have := h.mass_all D
    have := h.mass_all G
    have := h.mass_joint A (by decide)
    have := h.mass_joint B (by decide)
    unfold total fifth
    omega
  · have := r.pairs
    omega
  · have := r.centers
    omega

/-- It suffices to bound the fifth facet by the lower-dimensional
extremum. No direction or binary reading is required on this facet. -/
theorem LocalRules.bound (r : LocalRules w) (h : Caps w)
    (hf : fifth w ≤ L 5) : total w ≤ L 6 := by
  by_cases he : total w < 2 * outside w
  · exact (r.cutoff h he).trans Lower.ninety_six
  · have : 2 * L 5 ≤ L 6 := dimension_step 5
    unfold total at *
    omega

/-- Valid labels have integral simplex sites and no triple intersection
among active facets. -/
def Admitted (s : Site) : Prop :=
  s.1 + s.2.1 + s.2.2.1 + s.2.2.2.1 + s.2.2.2.2 = 4 ∧
  2 ≤ min s.1 1 + min s.2.1 1 + min s.2.2.1 1 + min s.2.2.2.1 1

def inventory := (T ++ F ++ C) ++ (G ++ A ++ B ++ D)
def onFifth (x : Site) : Bool := x.2.2.2.2 == 0

theorem inventory_nodup : inventory.Nodup := by decide +kernel

private theorem inventory_cases :
    ∀ a b c d : Fin 4, (a.val+b.val+c.val+d.val ≤ 4) →
      (2 ≤ min a.val 1 + min b.val 1 + min c.val 1 + min d.val 1) →
      (a.val, b.val, c.val, d.val, 4-(a.val+b.val+c.val+d.val)) ∈ inventory := by
  decide +kernel

theorem Admitted.mem {s : Site} (h : Admitted s) : s ∈ inventory := by
  rcases s with ⟨a,b,c,d,e⟩
  change a + b + c + d + e = 4 ∧ 2 ≤ min a 1 + min b 1 + min c 1 + min d 1 at h
  rw [show e = 4 - (a+b+c+d) by omega]
  exact inventory_cases ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩
    (show a + b + c + d ≤ 4 by omega) h.2

def loads (p : List Site) : Loads := fun x => p.count x

private theorem mass_cons (s p : List Site) (a : Site) :
    mass (loads (a :: p)) s = mass (loads p) s + s.count a := by
  induction s with
  | nil => simp [mass]
  | cons x s ih =>
    change (a :: p).count x + mass (loads (a :: p)) s =
      p.count x + mass (loads p) s + (x :: s).count a
    rw [ih, List.count_cons, List.count_cons]
    simp only [beq_iff_eq, eq_comm (a := a)]
    omega

theorem mass_filter {p : List Site} (hp : ∀ x ∈ p, Admitted x) (test : Site → Bool) :
    mass (loads p) (inventory.filter test) = (p.filter test).length := by
  induction p with
  | nil =>
    generalize inventory.filter test = s
    induction s <;> simp_all [mass, loads]
  | cons a p ih =>
    rw [mass_cons, ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)), List.filter_cons]
    split
    · next h =>
      rw [List.count_eq_one_of_mem (inventory_nodup.filter test)
        (List.mem_filter.mpr ⟨(hp a List.mem_cons_self).mem, h⟩)]
      rfl
    · next h =>
      rw [List.count_eq_zero_of_not_mem (by simp [h]), add_zero]

theorem total_eq {p : List Site} (hp : ∀ x ∈ p, Admitted x) :
    total (loads p) = p.length := by
  have h := mass_filter hp fun _ => true
  simpa only [List.filter_true, inventory, List.map_append, List.sum_append,
    total, outside, fifth, mass] using h

theorem fifth_eq {p : List Site} (hp : ∀ x ∈ p, Admitted x) :
    fifth (loads p) = (p.filter onFifth).length := by
  have h := mass_filter hp onFifth
  rw [show inventory.filter onFifth = G ++ A ++ B ++ D by decide] at h
  simpa only [List.map_append, List.sum_append, fifth, mass] using h

/-- A list of labelled sites, allowing repeats. The only global input
apart from the coordinate and local rules is the fifth-facet bound. -/
theorem labels_bound {p : List Site} (hp : ∀ x ∈ p, Admitted x)
    (r : LocalRules (loads p)) (h : Caps (loads p))
    (hf : (p.filter onFifth).length ≤ L 5) : p.length ≤ L 6 := by
  rw [← total_eq hp]
  exact r.bound h ((fifth_eq hp).trans_le hf)

end Zakharov.Six.SimplexFour

assert_kernel_only Zakharov.Six.SimplexFour.Cell.common_endpoint
assert_kernel_only Zakharov.Six.SimplexFour.LocalRules.cutoff
assert_kernel_only Zakharov.Six.SimplexFour.labels_bound
