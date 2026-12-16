import TetraStereo.Combinatorics.GeoDouble
import TetraStereo.Combinatorics.FiveCharts

/-!
# The tenth model has only one possible exceptional population

At height one, three corners and their three midpoints carry at most
eighteen labels in total. At equality every one of those sites occurs.
-/
namespace Zakharov.Cover
open Finset Family Ten
open scoped Classical

def site10 (j : ℕ) := model9[j]?.getD 0
def middle (w : ℕ → ℕ) := w 1 + w 6 + w 16 + w 4 + w 10 + w 12

variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {Y : Configuration (Fin n) 3}

def bottom (Y : Configuration (Fin n) 3) :=
  #(univ.filter fun i => Y i 2 = 0)

theorem bottom_le (hp : Pulls B Y) : bottom Y ≤ L 4 := by
  apply recurs_le stable_four
  apply B.flat (r:=2) _ ![fun i => Y i 0, fun i => Y i 1]
  intro l
  obtain ⟨m,c,hm,a,ha⟩ := hp l
  refine ⟨m,c,hm,![a 0,a 1],fun i hi => ?_⟩
  rw [ha i trivial]
  simp [Fin.sum_univ_succ,(mem_filter.mp hi).2]

theorem count10 (mem : ∀ i, Y i ∈ model9) :
    bottom Y + middle (fun j => pop Y (site10 j)) + pop Y (site10 2) = n := by
  have one : model9.all (fun p => decide ((if p 2 = 0 then 1 else 0) +
      middle (fun j => if p = site10 j then 1 else 0) + (if p = site10 2 then 1 else 0) = 1)) := by
    decide +kernel
  have eq (i : Fin n) : (if Y i 2 = 0 then 1 else 0) +
      middle (fun j => if Y i = site10 j then 1 else 0) +
        (if Y i = site10 2 then 1 else 0) = 1 :=
    of_decide_eq_true (List.all_eq_true.mp one (Y i) (mem i))
  simpa only [bottom,middle,pop,sum_add_distrib,Finset.sum_boole,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] using
      (Finset.sum_congr (s₁:=univ) rfl (fun i _ => eq i))

def Occupied (w : ℕ → ℕ) :=
  0 < w 1 ∧ 0 < w 6 ∧ 0 < w 16 ∧ 0 < w 4 ∧ 0 < w 10 ∧ 0 < w 12

theorem middle_cap (hp : Pulls B Y) (h : SolidClassification) :
    let w := fun j => pop Y (site10 j)
    middle w ≤ 18 ∧ (middle w = 18 → Occupied w) := by
  have ab := line hp h (site10 1) (site10 4) (site10 6) (by decide +kernel) (by decide +kernel)
  have ac := line hp h (site10 1) (site10 10) (site10 16) (by decide +kernel) (by decide +kernel)
  have bc := line hp h (site10 6) (site10 12) (site10 16) (by decide +kernel) (by decide +kernel)
  have r := mid_triangle _ _ _ (point hp (site10 1)) (point hp (site10 6)) (point hp (site10 16))
  dsimp only [middle,Occupied]
  omega

def Pinned (B : Base f 3) :=
  n = 43 ∧ L 4 = 21 ∧ L 5 = 42 ∧
  ∃ Y : Configuration (Fin n) 3, (∀ i, Y i ∈ model9) ∧ Pulls B Y ∧ bottom Y = 21 ∧
    middle (fun j => pop Y (site10 j)) = 18 ∧ pop Y (site10 2) = 4 ∧
      Occupied (fun j => pop Y (site10 j))

theorem pin (B : Base f 3) (hn : L 5 < n) (h : SolidClassification)
    (fit : Fits (fun i j => B.b j i) model9) : Pinned B := by
  obtain ⟨Y,mem,hp⟩ := fit
  have gen : Pulls B Y := hp
  have eq := count10 mem
  have bot := bottom_le gen
  have apex := point gen (site10 2)
  obtain ⟨lim,full⟩ := middle_cap gen h
  dsimp only [middle] at eq lim full
  have dbl : 2 * L 4 ≤ L 5 := dimension_step 4
  have := edel
  refine ⟨by omega,by omega,by omega,Y,mem,gen,by omega,?_,by omega,full (by omega)⟩
  dsimp only [middle]
  omega

assert_kernel_only bottom_le
assert_kernel_only count10
assert_kernel_only middle_cap
assert_kernel_only pin
end Zakharov.Cover
