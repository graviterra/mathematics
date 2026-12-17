import TetraStereo.Combinatorics.TernaryBudget

/-! # A sharp lift over the odd four-cube

The first four coordinates are the projected point. There are fourteen
horizontal triples and three independent choices of z. The fourth
coordinate ties the two blocks together.
-/
namespace Zakharov.OddLift
open Finset Edel

abbrev I := Fin 3 × Fin 14

def x (i : I) : ℤ := ([-1,-1,1,1,0,0,-1,-1,1,1,0,0,0,0] : List ℤ).getD i.2.val 0
def y (i : I) : ℤ := ([-1,1,-1,1,0,0,0,0,0,0,-1,-1,1,1] : List ℤ).getD i.2.val 0
def h (i : I) : ℤ := ([0,0,0,0,-1,1,-1,1,-1,1,-1,1,-1,1] : List ℤ).getD i.2.val 0
def z (i : I) : ℤ := (i.1.val : ℤ) - 1
def t (i : I) : ℤ := (if i.2.val ≥ 6 then 1 else 0) - (if i.1 = 1 then 1 else 0)
def model : Configuration I 5 := fun i => ![x i,y i,z i,t i,h i]

abbrev Bit (a : ℤ) := a = -1 ∨ a = 1
abbrev Dual (a b : ℤ) := Bit (a + b) ∧ Bit (a + -1*b)

theorem horizontal : ∀ i : Fin 14,
    (x (0,i) ≠ 0 → Dual (y (0,i)) (h (0,i))) ∧
    (y (0,i) ≠ 0 → Dual (x (0,i)) (h (0,i))) ∧
    (i.val < 6 → Dual (x (0,i)) (h (0,i)) ∧ Dual (y (0,i)) (h (0,i))) ∧
    (6 ≤ i.val → Dual (x (0,i)) (y (0,i)) ∧ Bit (h (0,i))) := by
  decide +kernel

theorem identify : ∀ i j : Fin 14, x (0,i) = x (0,j) →
    y (0,i) = y (0,j) → h (0,i) = h (0,j) → i = j := by
  decide +kernel

theorem projection : ∀ i : I, (-1 ≤ x i ∧ x i ≤ 1) ∧ (-1 ≤ y i ∧ y i ≤ 1) ∧
    (-1 ≤ z i ∧ z i ≤ 1) ∧ (-1 ≤ t i ∧ t i ≤ 1) ∧
    (x i + y i + z i + t i - 1) % 2 = 0 := by
  decide +kernel

variable {w : Comparison I} {a b : Row I}

theorem dual (ha : w.agrees a) (hb : w.agrees b)
    (pair : ∀ i, Dual (a (w.left i)) (b (w.left i))) : Fixed w a ∧ Fixed w b := by
  have u := two (ha.plus hb) (-1) 1 (fun i => (pair i).1)
  have v := two (ha.plus (hb.scale (-1))) (-1) 1 (fun i => (pair i).2)
  constructor <;> intro i j <;> have e := u i j <;> have f := v i j <;>
    dsimp only at e f <;> omega

theorem fixed_peak (ha : w.agrees a)
    (sm : ∀ i, -1 ≤ a (w.left i) ∧ a (w.left i) ≤ 1) (ne : avg w a ≠ 0) :
    Fixed w a ∧ ∀ i, a (w.left i) ≠ 0 := by
  rcases extreme ha sm ne with o|o
  · exact ⟨fun i j => (o i).trans (o j).symm,fun i => by rw [o]; decide⟩
  · exact ⟨fun i j => (o i).trans (o j).symm,fun i => by rw [o]; decide⟩

set_option maxHeartbeats 1000000 in
theorem bridge : ∀ i j : I,
    (z i ≠ 0 → t i = 0 ∨ t i = 1) ∧
    (t i ≠ 0 → z i = 0 ∨ t i = 1) ∧
    (t i = 1 → Bit (z i)) ∧
    (t i = t j → z i = z j → (i.2.val < 6 ↔ j.2.val < 6)) ∧
    (i.2 = j.2 → t i = t j → z i ≠ 0 → Bit (z j)) := by
  decide +kernel

theorem unit : UnitConfig model := by
  intro w A
  have X : w.agrees x := A 0
  have Y : w.agrees y := A 1
  have Z : w.agrees z := A 2
  have T : w.agrees t := A 3
  have H : w.agrees h := A 4
  obtain ⟨u,v,diff⟩ := w.mixed
  have ident (p : Fixed w x) (q : Fixed w y) (r : Fixed w h) :
      ∀ i j, (w.left i).2 = (w.left j).2 :=
    fun i j => identify _ _ (p i j) (q i j) (r i j)
  have finish (b : ∀ i j, (w.left i).2 = (w.left j).2) : False := by
    have ft : Fixed w t := by
      by_cases e : (w.left u).2.val < 6
      · apply two T (-1) 0
        intro i
        unfold t
        rw [b i u,if_neg (by omega : ¬ (w.left u).2.val ≥ 6)]
        split <;> omega
      · apply two T 0 1
        intro i
        unfold t
        rw [b i u,if_pos (by omega : (w.left u).2.val ≥ 6)]
        split <;> omega
    have fz : z (w.left u) = z (w.left v) := by
      by_cases e : ∃ i, z (w.left i) ≠ 0
      · obtain ⟨i,hi⟩ := e
        exact two Z (-1) 1 (fun j => (bridge _ _).2.2.2.2 (b i j) (ft i j) hi) u v
      push Not at e
      exact (e u).trans (e v).symm
    apply diff
    exact Prod.ext (Fin.ext (by unfold z at fz; omega)) (b u v)
  by_cases nx : avg w x ≠ 0
  · have p := fixed_peak X (fun i => (projection _).1) nx
    have q := dual Y H (fun i => (horizontal (w.left i).2).1 (p.2 i))
    exact finish (ident p.1 q.1 q.2)
  by_cases ny : avg w y ≠ 0
  · have p := fixed_peak Y (fun i => (projection _).2.1) ny
    have q := dual X H (fun i => (horizontal (w.left i).2).2.1 (p.2 i))
    exact finish (ident q.1 p.1 q.2)
  have nz : avg w z ≠ 0 ∨ avg w t ≠ 0 := by
    have r := residue (w := w) (u := fun i => x i + y i + z i + t i) 1 2
      (fun i => (projection _).2.2.2.2)
    rw [avg_add,avg_add,avg_add] at r
    omega
  have ftz : Fixed w t ∧ Fixed w z := by
    rcases nz with p|p
    · have f := fixed_peak Z (fun i => (projection _).2.2.1) p
      exact ⟨two T 0 1 (fun i => (bridge (w.left i) (w.left i)).1 (f.2 i)), f.1⟩
    have f := fixed_peak T (fun i => (projection _).2.2.2.1) p
    refine ⟨f.1,?_⟩
    by_cases one : t (w.left u) = 1
    · exact two Z (-1) 1 (fun i => (bridge (w.left i) (w.left i)).2.2.1
        ((f.1 i u).trans one))
    have zero (i) := ((bridge (w.left i) (w.left i)).2.1 (f.2 i)).resolve_right
      (fun e => one ((f.1 u i).trans e))
    exact fun i j => (zero i).trans (zero j).symm
  have b (i) := (bridge (w.left i) (w.left u)).2.2.2.1 (ftz.1 i u) (ftz.2 i u)
  by_cases small : (w.left u).2.val < 6
  · have pair (i) := (horizontal (w.left i).2).2.2.1 ((b i).mpr small)
    have p := dual X H (fun i => (pair i).1)
    have q := dual Y H (fun i => (pair i).2)
    exact finish (ident p.1 q.1 q.2)
  have pair (i) := (horizontal (w.left i).2).2.2.2 (not_lt.mp (mt (b i).mp small))
  have p := dual X Y (fun i => (pair i).1)
  exact finish (ident p.1 p.2 (two H (-1) 1 (fun i => (pair i).2)))

theorem size : Fintype.card I = 42 := by simp [I]

assert_kernel_only horizontal
assert_kernel_only identify
assert_kernel_only projection
assert_kernel_only dual
assert_kernel_only fixed_peak
assert_kernel_only bridge
assert_kernel_only unit
assert_kernel_only size
#print axioms Zakharov.OddLift.unit
end Zakharov.OddLift
