import TetraStereo.Combinatorics.LiftZFrame
/-! A nine-label layer forces divisibility by three of each barycentric moment. -/
namespace Zakharov.Family.LiftZ.Eight
open Ten Finset Face Cover
variable {n : ℕ} {Y : Configuration (Fin n) 3}
def level (d : I) (p : Point) : ℤ := ![p 0,p 1,p 2,3-p 0-p 1-p 2] d
def coeff (d : I) : Point := ![![1,0,0],![0,1,0],![0,0,1],![-1,-1,-1]] d
def shift (d : I) (t : ℤ) := if d=3 then t-3 else t

def plane (d : I) (u : ℤ) : Ticket :=
  ⟨2,1,1,![![u,0,0],![0,u,0],![0,0,u],![0,0,3-u]] d,
    ![![![0,0],![1,0],![0,1]],![![1,0],![0,0],![0,1]],
      ![![1,0],![0,1],![0,0]],![![1,0],![0,1],![-1,-1]]] d,
    [![0,0],![0,1],![0,2],![0,3],![1,0],![1,1],![1,2],![2,0],![2,1],![3,0]]⟩
def count (Y : Configuration (Fin n) 3) (d : I) (t : ℤ) : ℕ := ∑ i, if level d (Y i) = t then 1 else 0
def score (Y : Configuration (Fin n) 3) (d : I) (t : ℤ) (a : I) : ℤ :=
  ∑ i, if level d (Y i) = t then level a (Y i) else 0

set_option maxHeartbeats 3000000 in
theorem layers [Fact (n ≠ 9)] (h : CutRules Y) (mem : ∀ i, Y i ∈ model7)
    (d : I) {u : ℤ} (hu : u=0 ∨ u=1) :
    count Y d u ≤ 9 ∧ (count Y d u = 9 → ∀ a, (3:ℤ) ∣ score Y d u a) := by
  let S := univ.filter fun i => level d (Y i) = u
  have hcount : count Y d u = #S := by simp [count,S,sum_boole]
  have cert : ∀ (d : I) (u : Fin 2), model7.all (fun p =>
      decide (level d p = (u.val : ℤ)) == (plane d u.val).hit p) = true := by decide +kernel
  have eq (i) : (level d (Y i) = u) ↔ (plane d u).hit (Y i) = true := by
    rcases hu with rfl|rfl
    · simpa using congrArg (fun t : Bool => t=true) (beq_iff_eq.mp (List.all_eq_true.mp (cert d 0) _ (mem i)))
    · simpa using congrArg (fun t : Bool => t=true) (beq_iff_eq.mp (List.all_eq_true.mp (cert d 1) _ (mem i)))
  constructor
  · rw [hcount]
    have l := h.1 (plane d u) (by simp [plane,Ticket.good])
    change #S ≤ 9
    simp only [S,eq]
    exact l
  intro nine a
  rw [hcount] at nine
  have c (i) : (∑ j, coeff d j * Y i j) = shift d u ↔ level d (Y i) = u := by
    fin_cases d <;> simp [coeff,level,shift,Fin.sum_univ_three]
    omega
  have away : ∃ i, (∑ j, coeff d j * Y i j) ≠ shift d u := by
    by_contra! hc
    have all' (i) := (c i).mp (hc i)
    exact (Fact.out : n ≠ 9) (by simpa [S,all'] using nine)
  have mom := (h.2 (coeff d) (shift d u) away).2
  simp only [c] at mom
  have m := mom nine
  unfold score
  rw [← sum_filter]
  change (3:ℤ) ∣ ∑ i ∈ S, level a (Y i)
  fin_cases a
  · exact m 0
  · exact m 1
  · exact m 2
  · change (3:ℤ) ∣ ∑ i ∈ S, (3-Y i 0-Y i 1-Y i 2)
    simp only [sum_sub_distrib]
    exact dvd_sub (dvd_sub (dvd_sub (dvd_sum fun i _ => dvd_refl 3) (m 0)) (m 1)) (m 2)

assert_kernel_only layers
end Zakharov.Family.LiftZ.Eight
