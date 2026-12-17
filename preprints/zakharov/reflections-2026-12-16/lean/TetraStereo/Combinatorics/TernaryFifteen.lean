import TetraStereo.Combinatorics.TernarySeven

/-! # Fifteen independent gaps on a triangle

Each projected vertex carries four singletons and one pair. Each
midpoint carries four pairs. Any comparison lies over a single side.
-/
namespace Zakharov.OddLift.Side
open Finset
open Edel (avg Fixed avg_add residue extreme)

def bar (a : Fin 3) (i : I) : ℤ :=
  if i.2.val < 6 then if a = i.1 then 1 else -1
  else if a = i.1 then -1 else 0

def layer (a : Fin 3) := bar (a+1)
abbrev Gap := Fin 3 × Fin 5

def index (i : I) : Gap := (i.1, ⟨(i.2.val - 4)/2, by omega⟩)

def points (g : Gap → ℤ) : Configuration I 5 :=
  fun i => ![x i, y i, bar 0 i, bar 1 i, g (index i) * h i]

theorem rows : ∀ i : I, bar 0 i + bar 1 i + bar 2 i = -1 := by
  decide +kernel

theorem range : ∀ (a : Fin 3) (i : I), -1 ≤ bar a i ∧ bar a i ≤ 1 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
theorem side_data : ∀ (a : Fin 3) (i : I), bar a i = -1 →
    (x i + y i + layer a i - 1) % 2 = 0 ∧
    (x i ≠ 0 → Dual (y i) (h i) ∧ Dual (layer a i) (h i)) ∧
    (y i ≠ 0 → Dual (x i) (h i) ∧ Dual (layer a i) (h i)) ∧
    (layer a i ≠ 0 → Dual (x i) (h i) ∧ Dual (y i) (h i)) := by
  decide +kernel

def read (a : Fin 3) (r : Fin 3) : Row I :=
  if r = 0 then x else if r = 1 then y else layer a

def slot (a : Fin 3) (r : Fin 3) (b : ℤ) : Gap :=
  if r = 0 then (a, if b = -1 then 1 else 2)
  else if r = 1 then (a, if b = -1 then 3 else 4)
  else (if b = -1 then a+2 else a+1, 0)

theorem same_gap : ∀ (a r : Fin 3) (i : I), bar a i = -1 →
    read a r i ≠ 0 → index i = slot a r (read a r i) ∨ h i = 0 := by
  decide +kernel

theorem site : ∀ (a b c : Fin 3) (j : Fin 14),
    bar a (b,j) = -1 → bar a (c,j) = -1 →
    layer a (b,j) = layer a (c,j) → b = c := by
  decide +kernel

variable {w : Comparison I}
theorem edge (e : w.agrees (bar 0)) (f : w.agrees (bar 1)) :
    (∀ a, w.agrees (bar a)) ∧ ∃ a, ∀ i, bar a (w.left i) = -1 := by
  have all : ∀ a, w.agrees (bar a) := by
    intro a
    fin_cases a
    · exact e
    · exact f
    · apply ((w.constant (-1)).plus ((e.plus f).scale (-1))).congr
      intro i
      have := rows (w.left i)
      change -1 + -1 * (bar 0 (w.left i) + bar 1 (w.left i)) = bar 2 (w.left i)
      omega
  refine ⟨all, ?_⟩
  have s : avg w (fun i => bar 0 i + bar 1 i + bar 2 i) = -1 := by
    simp [avg,rows,w.mass]
  rw [avg_add,avg_add] at s
  have neg : ∃ a, avg w (bar a) < 0 := by
    by_contra! h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  obtain ⟨a,ha⟩ := neg
  refine ⟨a,?_⟩
  rcases extreme (all a) (fun i => range a _) ha.ne with lo|hi
  · exact lo
  have z : ∑ i, bar a (w.left i) = (w.len : ℤ) * avg w (bar a) := all a
  have pos : 0 < (w.len : ℤ) := by obtain ⟨i,_⟩ := w.mixed; have := i.isLt; omega
  have hn := mul_neg_of_pos_of_neg pos ha
  rw [← z] at hn
  simp [hi] at hn
  omega

theorem unit {g : Gap → ℤ} (nz : ∀ k, g k ≠ 0) : UnitConfig (points g) := by
  intro w A
  have X : w.agrees x := A 0
  have Y : w.agrees y := A 1
  have H : w.agrees (fun i => g (index i) * h i) := A 4
  obtain ⟨all,a,f⟩ := edge (w:=w) (A 2) (A 3)
  have L : w.agrees (layer a) := all _
  obtain ⟨u,v,ne⟩ := w.mixed
  have cancel (r : Fin 3) (fix : Fixed w (read a r))
      (nn : ∀ i, read a r (w.left i) ≠ 0) : w.agrees h := by
    apply Comparison.agrees.cancel (nz (slot a r (read a r (w.left u))))
    apply H.congr
    intro i
    rw [←fix i u]
    rcases same_gap a r _ (f i) (nn i) with eq|eq <;> simp only [eq,mul_zero]
  have finish (fx : Fixed w x) (fy : Fixed w y) (fl : Fixed w (layer a))
      (fh : Fixed w h) : False := by
    apply ne
    have e : (w.left u).2 = (w.left v).2 := identify _ _ (fx u v) (fy u v) (fh u v)
    refine Prod.ext ?_ e
    apply site a _ _ (w.left v).2
    · rw [← e]; exact f u
    · exact f v
    · have ll := fl u v
      change layer a ((w.left u).1,(w.left u).2) = layer a (w.left v) at ll
      rw [e] at ll
      exact ll
  have D (i) := side_data a _ (f i)
  by_cases nx : avg w x ≠ 0
  · obtain ⟨fx,q⟩ := fixed_peak X (fun i => (projection _).1) nx
    have hh := cancel 0 fx q
    obtain ⟨fy,fh⟩ := dual Y hh (fun i => ((D i).2.1 (q i)).1)
    exact finish fx fy (dual L hh (fun i => ((D i).2.1 (q i)).2)).1 fh
  by_cases ny : avg w y ≠ 0
  · obtain ⟨fy,q⟩ := fixed_peak Y (fun i => (projection _).2.1) ny
    have hh := cancel 1 fy q
    obtain ⟨fx,fh⟩ := dual X hh (fun i => ((D i).2.2.1 (q i)).1)
    exact finish fx fy (dual L hh (fun i => ((D i).2.2.1 (q i)).2)).1 fh
  have nl : avg w (layer a) ≠ 0 := by
    have r := residue (w:=w) (u:=fun i => x i + y i + layer a i) 1 2 (fun i => (D i).1)
    rw [avg_add,avg_add] at r
    omega
  obtain ⟨fl,q⟩ := fixed_peak L (fun i => range (a+1) _) nl
  have hh := cancel 2 fl q
  obtain ⟨fx,fh⟩ := dual X hh (fun i => ((D i).2.2.2 (q i)).1)
  exact finish fx (dual Y hh (fun i => ((D i).2.2.2 (q i)).2)).1 fl fh

theorem size : Fintype.card I = 42 ∧ Fintype.card Gap = 15 := by decide +kernel

assert_kernel_only side_data
assert_kernel_only same_gap
assert_kernel_only edge
assert_kernel_only unit
assert_kernel_only size
#print axioms Zakharov.OddLift.Side.unit
end Zakharov.OddLift.Side

