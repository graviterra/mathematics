import TetraStereo.Combinatorics.GeoApexCentre

/-!
# The three sloping faces of the exceptional pyramid

Use the three symmetric coordinates x, y, 4 − x − y − 2z. If one face
has no label at height zero, adding z − 1 to its coordinate embeds the
entire support in the size-three simplex. Otherwise that face forces an
extra direction via its occupied middle segment.
-/
namespace Zakharov.Cover
open Finset Family Ten
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {Y : Configuration (Fin n) 3}

def across (k : Fin 3) (p : Point) : ℤ := ![p 0, p 1, 4 - p 0 - p 1 - 2 * p 2] k

def along (k : Fin 3) (p : Point) : ℤ := if k = 0 then p 1 else p 0

def slant (Y : Configuration (Fin n) 3) (k : Fin 3) : Support (Fin n) :=
  fun i => across k (Y i) = 0

def shear (k : Fin 3) (u : ℤ) (p : Point) : Point :=
  ![across k p + u * (p 2 - 1), along k p, p 2]

theorem shear_pulls (hp : Pulls B Y) (k : Fin 3) (u : ℤ) :
    Pulls B (fun i => shear k u (Y i)) := by
  intro l
  obtain ⟨d,c,hd,a,ha⟩ := hp l
  fin_cases k
  · refine ⟨d,c+u*a 0,hd,![a 0,a 1,a 2-u*a 0],fun i _ => ?_⟩
    rw [ha i trivial]
    simp [Fin.sum_univ_succ,shear,across,along]
    ring
  · refine ⟨d,c+u*a 1,hd,![a 1,a 0,a 2-u*a 1],fun i _ => ?_⟩
    rw [ha i trivial]
    simp [Fin.sum_univ_succ,shear,across,along]
    ring
  · refine ⟨d,c+(4-u)*a 1,hd,![-a 1,a 0-a 1,a 2+(u-2)*a 1],fun i _ => ?_⟩
    rw [ha i trivial]
    simp [Fin.sum_univ_succ,shear,across,along]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem shear_fit (mem : ∀ i, Y i ∈ model9) (hp : Pulls B Y) (k : Fin 3)
    (empty : ¬ ∃ i, slant Y k i ∧ Y i 2 = 0) :
    Fits (fun i j => B.b j i) model7 := by
  have safe : model9.all (fun p => decide (∀ j : Fin 3,
      ¬ (across j p = 0 ∧ p 2 = 0) → shear j 1 p ∈ model7)) := by decide +kernel
  refine ⟨fun i => shear k 1 (Y i),fun i => ?_,shear_pulls hp k 1⟩
  exact (of_decide_eq_true (List.all_eq_true.mp safe (Y i) (mem i))) k
    (fun h => empty ⟨i,h⟩)

theorem apex_label (top : pop Y (site10 2) = 4) :
    ∃ a, Y a 2 = 2 ∧ ∀ k, slant Y k a := by
  have hpos : 0 < pop Y (site10 2) := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
  have eq := (mem_filter.mp ha).2
  refine ⟨a,?_⟩
  simp only [slant,eq]
  decide +kernel

set_option maxRecDepth 8000 in
theorem middle_segment (occ : Occupied (fun j => pop Y (site10 j))) (k t : Fin 3) :
    ∃ i, slant Y k i ∧ Y i 2 = 1 ∧ along k (Y i) = t.val := by
  have find : ∀ j v : Fin 3, ∃ u : Fin 17,
      (u.val = 1 ∨ u.val = 6 ∨ u.val = 16 ∨ u.val = 4 ∨ u.val = 10 ∨ u.val = 12) ∧
      across j (site10 u.val) = 0 ∧ site10 u.val 2 = 1 ∧
        along j (site10 u.val) = v.val := by decide +kernel
  obtain ⟨u,h,hu⟩ := find k t
  have pos : 0 < pop Y (site10 u.val) := by
    rcases occ with ⟨a,b,c,d,e,f⟩
    rcases h with h|h|h|h|h|h <;> rw [h] <;> assumption
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  refine ⟨i,?_⟩
  simp only [slant,(mem_filter.mp hi).2]
  exact hu

theorem slant_gain (hp : Pulls B Y) (top : pop Y (site10 2) = 4)
    (occ : Occupied (fun j => pop Y (site10 j))) (k : Fin 3)
    (bot : ∃ i, slant Y k i ∧ Y i 2 = 0) :
    ∃ r, f.data (slant Y k) r ∧ ¬ Generated (fun i j => B.b j i) (slant Y k) r := by
  obtain ⟨a,za,ha⟩ := apex_label top
  obtain ⟨w,he,hz,ht⟩ := side_comparison (slant Y k) (fun i => Y i 2)
    (fun i => along k (Y i)) bot ⟨a,ha k,za⟩ (middle_segment occ k)
  have onFace : w.On (slant Y k) := by
    rw [←he]
    exact fun i => ⟨i,rfl⟩
  have good (j : Fin 3) : w.agrees (fun i => shear k 0 (Y i) j) := by
    fin_cases j
    · refine (w.constant 0).congr fun i => ?_
      simp [shear,show across k (Y (w.left i)) = 0 from onFace i]
    · exact ht
    · exact hz
  rw [←he]
  exact f.forced_gain w (fun l => (shear_pulls hp k 0 l).agrees (fun _ => trivial) good)

assert_kernel_only slant_gain
assert_kernel_only shear_fit
end Zakharov.Cover
