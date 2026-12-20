import TetraStereo.Combinatorics.RankBranch
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Binary search on countably many real rank coordinates.

A single bit bisects the interval of one coordinate. Both children
contain the midpoint. The Cantor schedule visits each index
infinitely often. No real-arithmetic test is used by the search. -/

namespace Graviterra.BoxTree
open Filter Topology RankBranch

abbrev Caps := ℕ → ℕ
abbrev Table := ℕ → ℝ

/-- Cantor diagonal schedule. A pair is (term, digit), both zero based.
Within a diagonal the term increases from zero to the diagonal number. -/
def diagonal : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let p := diagonal n
    if p.2 = 0 then (0,p.1+1) else (p.1+1,p.2-1)

/-- Number of digits before the diagonal of index d. -/
def triangle : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle n + (n+1)

theorem twice_triangle (d : ℕ) : 2 * triangle d = d * (d+1) := by
  induction d with
  | zero => rfl
  | succ n ih => rw [triangle,mul_add,ih]; ring

def position (i j : ℕ) : ℕ := triangle (i+j) + i

theorem position_formula (i j : ℕ) :
    position i j = (i+j) * (i+j+1) / 2 + i := by
  rw [position,← twice_triangle]
  omega

private theorem before {i j k l : ℕ} (h : i+j < k+l) :
    position i j < position k l := by
  have mono : Monotone triangle :=
    monotone_nat_of_le_succ (fun n => by rw [triangle]; omega)
  have cmp := mono (show i+j+1 ≤ k+l from h)
  rw [triangle] at cmp
  unfold position
  omega

/-- The precise priority order in Section 3 of Selection.md. -/
theorem position_lt_iff (i j k l : ℕ) :
    position i j < position k l ↔ i+j < k+l ∨ (i+j = k+l ∧ i < k) := by
  rcases lt_trichotomy (i+j) (k+l) with h | h | h
  · exact iff_of_true (before h) (.inl h)
  · unfold position
    rw [h]
    omega
  · have g := before h
    omega

@[simp] theorem position_diagonal (n : ℕ) :
    position (diagonal n).1 (diagonal n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold position at ih ⊢
    rw [diagonal]
    split
    · rename_i h
      dsimp only
      rw [h,add_zero] at ih
      rw [zero_add,triangle]
      omega
    · rename_i h
      dsimp only
      rw [show (diagonal n).1 + 1 + ((diagonal n).2 - 1) =
        (diagonal n).1 + (diagonal n).2 by omega]
      omega

@[simp] theorem diagonal_position (i j : ℕ) :
    diagonal (position i j) = (i,j) := by
  obtain ⟨k,l,h⟩ : ∃ k l, diagonal (position i j) = (k,l) :=
    ⟨_,_,rfl⟩
  have e := position_diagonal (position i j)
  rw [h] at e
  change position k l = position i j at e
  have a := position_lt_iff i j k l
  have b := position_lt_iff k l i j
  rw [h,Prod.mk.injEq]
  omega

theorem right_le_position (i j : ℕ) : j ≤ position i j := by
  have h : ∀ n, n ≤ triangle n := by
    intro n
    cases n with
    | zero => rfl
    | succ n => rw [triangle]; omega
  exact (Nat.le_add_left j i).trans ((h (i+j)).trans (Nat.le_add_right _ _))

theorem diagonal_left_le (n : ℕ) : (diagonal n).1 ≤ n := by
  have h := position_diagonal n
  unfold position at h
  omega

theorem diagonal_right_le (n : ℕ) : (diagonal n).2 ≤ n :=
  (right_le_position _ _).trans_eq (position_diagonal n)

/-- Midpoint bisection. The word is stored most significant bit first. -/
def half (p : ℚ × ℚ) (b : ℕ) : ℚ × ℚ :=
  if b % 2 = 0 then (p.1, (p.1+p.2)/2) else ((p.1+p.2)/2, p.2)

def seg (u : Caps) (i : ℕ) : ℕ → ℕ → ℚ × ℚ
  | 0, _ => (0, u i)
  | n+1, w =>
    let p := seg u i n (w / 2)
    if (diagonal n).1 = i then half p w else p

def lo (u : Caps) (n w i : ℕ) := (seg u i n w).1
def hi (u : Caps) (n w i : ℕ) := (seg u i n w).2

theorem bounds (u : Caps) (n w i : ℕ) :
    0 ≤ lo u n w i ∧ lo u n w i ≤ hi u n w i ∧ hi u n w i ≤ u i := by
  unfold lo hi
  induction n generalizing w with
  | zero => simp [seg]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (w/2)
    rw [seg]
    split
    · unfold half
      split <;> dsimp only <;> exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨a,b,c⟩

theorem parent (u : Caps) (n w i : ℕ) :
    lo u n (w/2) i ≤ lo u (n+1) w i ∧ hi u (n+1) w i ≤ hi u n (w/2) i := by
  have h := (bounds u n (w/2) i).2.1
  unfold lo hi at *
  rw [seg]
  split
  · unfold half
    split <;> dsimp only <;> exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl,le_rfl⟩

theorem halves (u : Caps) (n w i : ℕ) (h : (diagonal n).1 = i) :
    2 * (hi u (n+1) w i - lo u (n+1) w i) =
      hi u n (w/2) i - lo u n (w/2) i := by
  simp only [lo, hi, seg, h, ↓reduceIte, half]
  split <;> dsimp only <;> ring

theorem encloses (u : Caps) (x : Table) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ u i) (n : ℕ) :
    ∃ w < 2^n, ∀ i, (lo u n w i : ℝ) ≤ x i ∧ x i ≤ hi u n w i := by
  induction n with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simpa [lo,hi,seg] using hx
  | succ n ih =>
    obtain ⟨v,hv,h⟩ := ih
    let j := (diagonal n).1
    by_cases a : x j ≤ ((lo u n v j : ℝ) + hi u n v j)/2
    · refine ⟨2*v, by rw [pow_succ]; omega, fun i => ?_⟩
      have h0 : 2*v/2 = v := by omega
      by_cases e : j = i
      · subst i
        simpa [lo,hi,seg,half,h0,j] using And.intro (h j).1 a
      · simpa [lo,hi,seg,h0,show (diagonal n).1 ≠ i from e] using h i
    · refine ⟨2*v+1, by rw [pow_succ]; omega, fun i => ?_⟩
      have h0 : (2*v+1)/2 = v := by omega
      have h1 : (2*v+1)%2 ≠ 0 := by omega
      by_cases e : j = i
      · subst i
        simpa only [lo,hi,seg,half,h0,h1,j,↓reduceIte,Rat.cast_div,Rat.cast_add,
          Rat.cast_ofNat] using And.intro (le_of_not_ge a) (h j).2
      · simpa only [lo,hi,seg,h0,show (diagonal n).1 ≠ i from e,↓reduceIte] using h i

/-- Nonnegative polynomials. Clear denominators and put the two signs
on opposite sides for a general rational polynomial inequality. -/
inductive Poly where
  | num (n : ℕ)
  | var (i : ℕ)
  | plus (p q : Poly)
  | times (p q : Poly)
  deriving DecidableEq

def Poly.read {K : Type*} [Semiring K] (x : ℕ → K) : Poly → K
  | num n => n
  | var i => x i
  | plus p q => read x p + read x q
  | times p q => read x p * read x q

theorem Poly.cast (p : Poly) (x : ℕ → ℚ) :
    ((p.read x : ℚ) : ℝ) = p.read (fun i => (x i : ℝ)) := by
  induction p <;> simp [read, *]

theorem Poly.mono (p : Poly) {x y : Table} (h : ∀ i, 0 ≤ x i) (le : ∀ i, x i ≤ y i) :
    0 ≤ p.read x ∧ p.read x ≤ p.read y := by
  induction p with
  | num n => simp [read]
  | var i => exact ⟨h i, le i⟩
  | plus p q ih jh => exact ⟨add_nonneg ih.1 jh.1, add_le_add ih.2 jh.2⟩
  | times p q ih jh =>
    exact ⟨mul_nonneg ih.1 jh.1, mul_le_mul ih.2 jh.2 jh.1 (ih.1.trans ih.2)⟩

abbrev Tests := ℕ → Poly × Poly

/-- A possibly different witness at each finite stage suffices. -/
def Feasible (u : Caps) (c : Tests) : Prop :=
  ∀ n, ∃ x : Table, (∀ i, 0 ≤ x i ∧ x i ≤ u i) ∧
    ∀ j < n, (c j).1.read x ≤ (c j).2.read x

def passes (u : Caps) (c : Tests) (n w : ℕ) : Prop :=
  ∀ j < n, (c j).1.read (lo u n w) ≤ (c j).2.read (hi u n w)

instance (u : Caps) (c : Tests) (n w : ℕ) : Decidable (passes u c n w) := by
  unfold passes
  infer_instance

def ok (u : Caps) (c : Tests) : ℕ → ℕ → Prop
  | 0, w => w < 1
  | n+1, w => w < 2^(n+1) ∧ passes u c (n+1) w ∧ ok u c n (w/2)

instance decOk (u : Caps) (c : Tests) (n w : ℕ) : Decidable (ok u c n w) := by
  induction n generalizing w with
  | zero => rw [ok]; infer_instance
  | succ n ih => rw [ok]; letI := ih (w/2); infer_instance

theorem passBelow (u : Caps) (c : Tests) (n w : ℕ) (x : Table)
    (bound : w < 2^n) (h : ∀ i, (lo u n w i : ℝ) ≤ x i ∧ x i ≤ hi u n w i)
    (sat : ∀ j < n, (c j).1.read x ≤ (c j).2.read x) : ok u c n w := by
  induction n generalizing w with
  | zero => simpa [ok] using bound
  | succ n ih =>
    refine ⟨bound, ?_, ih (w/2) ?_ ?_ (fun j hj => sat j (by omega))⟩
    · intro j hj
      have h0 : ∀ i, (0:ℝ) ≤ lo u (n+1) w i := fun i =>
        by exact_mod_cast (bounds u (n+1) w i).1
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Poly.cast, Poly.cast]
      exact ((Poly.mono _ h0 (fun i => (h i).1)).2.trans (sat j hj)).trans
        (Poly.mono _ (fun i => (h0 i).trans (h i).1) (fun i => (h i).2)).2
    · rw [pow_succ] at bound
      omega
    · intro i
      have p := parent u n w i
      have a : (lo u n (w/2) i : ℝ) ≤ lo u (n+1) w i := by exact_mod_cast p.1
      have b : (hi u (n+1) w i : ℝ) ≤ hi u n (w/2) i := by exact_mod_cast p.2
      exact ⟨a.trans (h i).1, (h i).2.trans b⟩

theorem width {u c n w} (h : ok u c n w) : w < 2^n := by
  cases n with
  | zero => simpa [ok] using h
  | succ n => exact h.1

/-- A finite rational check at one depth. -/
def alive (u : Caps) (c : Tests) (n : ℕ) :=
  ∃ w < 2^n, ok u c n w

instance (u : Caps) (c : Tests) (n : ℕ) : Decidable (alive u c n) := by
  unfold alive
  infer_instance

theorem survives (u : Caps) (c : Tests) (hf : Feasible u c) (n : ℕ) :
    alive u c n := by
  obtain ⟨x,hx,hc⟩ := hf n
  obtain ⟨w,hw,h⟩ := encloses u x hx n
  exact ⟨w,hw,passBelow u c n w x hw h hc⟩

/-- A surviving word at each depth is enough, even without knowing
that the surviving boxes intersect any of the constraints. -/
def fromLevels (u : Caps) (c : Tests) (h : ∀ n, alive u c n) : Search where
  ok := ok u c
  test := decOk u c
  bound := width
  parent := fun h => h.2.2
  feasible n := by
    obtain ⟨w,_,hw⟩ := h n
    exact ⟨w,hw⟩

def tree (u : Caps) (c : Tests) (hf : Feasible u c) : Search :=
  fromLevels u c (survives u c hf)

#print axioms position_formula
#print axioms position_lt_iff
#print axioms position_diagonal
#print axioms diagonal_position
#print axioms encloses
#print axioms tree
end Graviterra.BoxTree
