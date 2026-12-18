import TetraStereo.Combinatorics.GeoHalfTree
import TetraStereo.Combinatorics.GeoHalfBound

/-! # Reducing widths two through four to explicit finite certificates -/
namespace Zakharov.Slice.Half
variable {m : ℕ} {x y : Row (Fin m)} {o t : Fin m}

def lines (q w a b : ℤ) : List Pt :=
  if q+w = 5 then [(2,a),(4,b)] else [(2,a)]

def admits (p q d w a b : ℤ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ d ∧ 2*d ≤ w ∧ 2 ≤ w ∧ w ≤ 4 ∧
  2 < q+w ∧
  (2*a*w ≤ p*(q+w-2)+(p+d)*(2-q) ∧ p*(q+w-2)+(p+d)*(2-q) ≤ (2*a+2)*w) ∧
  (if q+w = 5 then 2*b*w ≤ p*(q+w-4)+(p+d)*(4-q) ∧
    p*(q+w-4)+(p+d)*(4-q) ≤ (2*b+2)*w else b = 0)

def lattice : List Pt :=
  (List.range 20).flatMap fun (i : ℕ) => (List.range 6).map fun (j : ℕ) => ((i:ℤ)-8,(j:ℤ))

def candidates (p q d w a b : ℤ) : List Pt :=
  lattice.filter fun u => decide (q ≤ u.2 ∧ u.2 ≤ q+w) &&
    compatible (lines q w a b) (p,q) u &&
    compatible (lines q w a b) u (p+d,q+w)

def Handled (p q d w a b : ℤ) : Prop :=
  ∃ tree : Tree, tree.check w (lines q w a b) (candidates p q d w a b) = true

theorem narrow_box (bands : Bands x y)
    (range : ∀ i, y o ≤ y i ∧ y i ≤ y t)
    {w : ℤ} (width : y t = y o + w) (dx : 0 ≤ 2*(x t-x o))
    (half : 2*(x t-x o) ≤ w) (short : w ≤ 4)
    (origin : 0 ≤ x o ∧ x o ≤ 1 ∧ 0 ≤ y o ∧ y o ≤ 1)
    (high : 2 < y t) (i : Fin m) : (x i,y i) ∈ lattice := by
  have cut := cut_bound bands range (by omega) (k:=1) (h:=1) (by decide)
    (by omega) (by omega)
  have h := cut i t
  have j := cut o i
  have yb := range i
  unfold lattice
  apply List.mem_flatMap.mpr
  refine ⟨(x i+8).toNat,List.mem_range.mpr (show (x i+8).toNat < 20 by omega),?_⟩
  exact List.mem_map.mpr ⟨(y i).toNat,List.mem_range.mpr (show (y i).toNat < 6 by omega),Prod.ext
    (show (((x i+8).toNat : ℤ)-8) = x i by omega) (show ((y i).toNat : ℤ) = y i by omega)⟩

theorem solve_box (all : ∀ p q d w a b, admits p q d w a b → Handled p q d w a b)
    (bands : Bands x y) (range : ∀ i, y o ≤ y i ∧ y i ≤ y t)
    {w : ℤ} (width : y t = y o+w) (dx : 0 ≤ 2*(x t-x o))
    (half : 2*(x t-x o) ≤ w) (short : w ≤ 4)
    (origin : 0 ≤ x o ∧ x o ≤ 1 ∧ 0 ≤ y o ∧ y o ≤ 1)
    (high : 2 < y t) (minimal : MinWidth x y w) : Fits x y := by
  obtain ⟨a,ha⟩ := bands 1 ⟨o,by omega⟩ ⟨t,by omega⟩
  have ga := ha o t (by omega) (by omega)
  have aux : ∃ b, admits (x o) (y o) (x t-x o) w a b ∧ guarded x y (lines (y o) w a b) := by
    have none : guarded x y [] := by intro i j; rfl
    have fine : 2*a*w ≤ x o*(y o+w-2)+x t*(2-y o) ∧
        x o*(y o+w-2)+x t*(2-y o) ≤ (2*a+2)*w := by
      simpa [width] using ga
    by_cases e : y o+w = 5
    · obtain ⟨b,hb⟩ := bands 2 ⟨o,by omega⟩ ⟨t,by omega⟩
      refine ⟨b,⟨by omega,by omega,by omega,by omega,by omega,half,by omega,short,by omega,
        by simpa using fine,?_⟩,?_⟩
      · rw [if_pos e]
        simpa [width] using hb o t (by omega) (by omega)
      · unfold lines
        rw [if_pos e]
        exact cons (cons none (r:=4) (a:=b) hb) (r:=2) ha
    · refine ⟨0,⟨by omega,by omega,by omega,by omega,by omega,half,by omega,short,by omega,
        by simpa using fine,by rw [if_neg e]⟩,?_⟩
      unfold lines
      rw [if_neg e]
      exact cons none (r:=2) ha
  obtain ⟨b,g,hg⟩ := aux
  obtain ⟨tr,cert⟩ := all _ _ _ _ _ _ g
  refine tr.sound minimal hg _ (fun i => ?_) cert
  apply List.mem_filter.mpr
  refine ⟨narrow_box bands range width dx half short origin high i,?_⟩
  have eq : x o + (x t-x o) = x t := by omega
  simp only [Bool.and_eq_true,decide_eq_true_eq,eq,← width]
  exact ⟨⟨range i,hg o i⟩,hg i t⟩

assert_kernel_only solve_box
end Zakharov.Slice.Half
