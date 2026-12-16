import TetraStereo.ZakharovProfiles
import Mathlib.Tactic.Linarith

/-!
# Tetrahedral accounting without the large-facet tables

At mass 46 the centered-line obstruction suffices. At masses 43 through 45
every survivor must have a large facet.
-/

namespace Zakharov

/-- Data supplied by an integral line section through the central site.
The two remaining rank-two preimages carry at most four labels each. -/
structure Section where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  l : ℕ
  u : ℕ
  hl : a+1≤b
  hm : c+1≤d
  hr : e+1≤f
  hsmall : d≤c+1
  hlo : 2*c ≤ a+e
  hhi : b+f ≤ 2*d
  cover : l+u=9
  low : a+e=2*c → l ≤ 4
  high : b+f=2*d → u ≤ 4

theorem Section.impossible (s : Section) : False :=
  no_centered_nine s.hl s.hm s.hr s.hsmall s.hlo s.hhi s.cover s.low s.high

def Centered (x y c : ℕ) : Prop :=
  x+y+c ≤ 9 ∧
  (x+y+c = 9 → ∃ t : Prism, t.sum = c+2*y ∧ t.oddCount = c) ∧
  (x=3 → y=3 → c=3 → Nonempty Section)

private def OuterShort (x y c : ℕ) : Prop :=
  x+y+c ≤ 8 ∨ (x=1 ∧ c=4 ∧ y=4) ∨ (x=4 ∧ c=4 ∧ y=1)

private theorem outerShort {x y c : ℕ} (hx : x≤4) (hy : y≤4) (hc : c≤4)
    (h : Centered x y c) : OuterShort x y c := by
  obtain ⟨h,hp,hs⟩ := h
  rcases three_level hx hc hy (by omega) (fun he => hp (by omega)) with hs'|hs'|hs'|hs'
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl hs')
  · obtain ⟨s⟩ := hs hs'.1 hs'.2.2 hs'.2.1
    exact s.impossible.elim
  · exact Or.inr (Or.inr hs')

/-- A column at vertex j consists of the three edge sites 2e_i+e_j.
Each pair surrounds the center of a different facet. -/
structure Column (a b c : Fin 5) where
  x : Fin 5
  y : Fin 5
  z : Fin 5
  xPair : Centered y z a
  yPair : Centered x z b
  zPair : Centered x y c

variable {a b c d : Fin 5}

def Column.mass (u : Column a b c) : ℕ := u.x.val+u.y.val+u.z.val

private theorem column_score (a b c x y z : Fin 5)
    (ha : OuterShort y z a) (hb : OuterShort x z b) (hc : OuterShort x y c) :
    3*(x.val+y.val+z.val)+2*(a.val+b.val+c.val) ≤ 43 ∧
      (10 ≤ a.val+b.val+c.val → 3*(x.val+y.val+z.val)+2*(a.val+b.val+c.val) ≤ 42) := by
  rcases ha with h₁|h₁|h₁ <;> rcases hb with h₂|h₂|h₂ <;>
    rcases hc with h₃|h₃|h₃ <;> omega

theorem Column.bound (u : Column a b c) :
    3*u.mass+2*(a.val+b.val+c.val) ≤ 43 ∧
      (10 ≤ a.val+b.val+c.val → 3*u.mass+2*(a.val+b.val+c.val) ≤ 42) := by
  have ha := outerShort (Nat.le_of_lt_succ u.y.isLt) (Nat.le_of_lt_succ u.z.isLt)
    (Nat.le_of_lt_succ a.isLt) u.xPair
  have hb := outerShort (Nat.le_of_lt_succ u.x.isLt) (Nat.le_of_lt_succ u.z.isLt)
    (Nat.le_of_lt_succ b.isLt) u.yPair
  have hc := outerShort (Nat.le_of_lt_succ u.x.isLt) (Nat.le_of_lt_succ u.y.isLt)
    (Nat.le_of_lt_succ c.isLt) u.zPair
  exact column_score a b c u.x u.y u.z ha hb hc

/-- The four centers, six edge-pairs and four vertices. The face vector
records the incidence identity for the four facet masses. -/
structure Tetrahedron (n : ℕ) where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  A : Column b c d
  B : Column a c d
  C : Column a b d
  D : Column a b c
  V : ℕ
  f : Fin 4 → Fin 21
  total : n = V + a.val+b.val+c.val+d.val + A.mass+B.mass+C.mass+D.mass
  incidence : (f 0).val+(f 1).val+(f 2).val+(f 3).val =
    3*V + a.val+b.val+c.val+d.val + 2*(A.mass+B.mass+C.mass+D.mass)

theorem Tetrahedron.bound {n : ℕ} (t : Tetrahedron n) : n ≤ 45 := by
  have h : 9*n ≤ 412 := by
    linarith only [t.total,t.incidence,t.A.bound.1,t.B.bound.1,t.C.bound.1,t.D.bound.1,
      Nat.le_of_lt_succ (t.f 0).isLt, Nat.le_of_lt_succ (t.f 1).isLt,
      Nat.le_of_lt_succ (t.f 2).isLt, Nat.le_of_lt_succ (t.f 3).isLt]
  omega

theorem Tetrahedron.large {n : ℕ} (t : Tetrahedron n) (hn : 43≤n) :
    ∃ i, 19≤(t.f i).val := by
  by_contra h
  push_neg at h
  have hf : (t.f 0).val+(t.f 1).val+(t.f 2).val+(t.f 3).val ≤ 72 := by
    linarith only [Nat.le_of_lt_succ (h 0),Nat.le_of_lt_succ (h 1),
      Nat.le_of_lt_succ (h 2),Nat.le_of_lt_succ (h 3)]
  have hl : 14 ≤ t.a.val+t.b.val+t.c.val+t.d.val := by
    linarith only [t.total,t.incidence,hf,hn,Nat.zero_le t.V]
  have hA := t.A.bound.2 (by omega)
  have hB := t.B.bound.2 (by omega)
  have hC := t.C.bound.2 (by omega)
  have hD := t.D.bound.2 (by omega)
  linarith only [hA,hB,hC,hD,hn,hf,t.total,t.incidence]

assert_kernel_only Zakharov.Column.bound
assert_kernel_only Zakharov.Tetrahedron.bound
assert_kernel_only Zakharov.Tetrahedron.large

end Zakharov
