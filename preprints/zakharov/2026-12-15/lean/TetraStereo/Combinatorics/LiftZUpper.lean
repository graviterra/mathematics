import TetraStereo.Combinatorics.GeoActualFinal

/-! Occupancy rigidity of the high layers of the 4-by-4-by-2 pyramid. -/
namespace Zakharov.Family.LiftZ
open Ten Finset Cover ModelFilter
abbrev Array := Configuration (Fin 20) 3
def w (Y : Array) (k : ℕ) := ∑ i, ind model9 (Y i) k
variable {Y : Array}

theorem nonneg (Y : Array) (k : ℕ) : 0 ≤ w Y k := by
  exact sum_nonneg fun i _ => by unfold ind;split <;> decide

theorem equation (mem : ∀ i, Y i ∈ model9) (l : Form) (v : Point → ℤ) (eq : matchRow model9 l v) :
    dot (w Y) l = ∑ i, v (Y i) := by
  have e : dot (w Y) l = ∑ i, dot (ind model9 (Y i)) l := by
    clear eq
    induction l with
    | nil => simp [dot]
    | cons p l ih =>
      obtain ⟨a,k⟩ := p
      simp only [dot,sum_add_distrib,ih,w,mul_sum]
  rw [e]
  exact sum_congr rfl fun i _ =>
    of_decide_eq_true (List.all_eq_true.mp eq _ (mem i))

theorem sum20 (mem : ∀ i, Y i ∈ model9) (l : Form)
    (eq : matchRow model9 l (fun _ => 1)) : dot (w Y) l = 20 := by
  simpa using equation mem l _ eq

theorem capacity (mem : ∀ i, Y i ∈ model9) (h : CutRules Y) (t : Ticket)
    (k : ℤ) (l : Form) (ht : t.good) (price : (FourCover.cap t : ℤ) = k)
    (eq : matchRow model9 l (fun p => if t.hit p then 1 else 0)) :
    dot (w Y) l ≤ k := by
  rw [equation mem _ _ eq,← price,Finset.sum_boole]
  exact_mod_cast h.1 t ht

def inPlane (v : Fin 3 → ℤ) (c : ℤ) (p : Point) := (∑ j, v j * p j) = c
instance (v : Fin 3 → ℤ) (c : ℤ) (p : Point) : Decidable (inPlane v c p) := by
  unfold inPlane
  infer_instance

theorem moment (mem : ∀ i, Y i ∈ model9) (h : CutRules Y)
    (v : Fin 3 → ℤ) (c : ℤ) (j : Fin 3) (pop val : Form)
    (eq : matchRow model9 pop (fun p => if inPlane v c p then 1 else 0))
    (eq' : matchRow model9 val (fun p => if inPlane v c p then p j else 0))
    (nine : dot (w Y) pop = 9) : (3:ℤ) ∣ dot (w Y) val := by
  rw [equation mem _ _ eq,Finset.sum_boole] at nine
  rw [equation mem _ _ eq',← sum_filter]
  have size : #(univ.filter fun i => inPlane v c (Y i)) = 9 := by omega
  have away : ∃ i, ∑ k, v k * Y i k ≠ c := by
    by_contra! all
    simp [inPlane,all] at size
  exact (h.2 v c away).2 size j


def Fixed (Y : Array) :=
  w Y 1 = 1 ∧ w Y 2 = 2 ∧ w Y 4 = 2 ∧ w Y 6 = 1 ∧ w Y 10 = 2 ∧ w Y 12 = 2 ∧ w Y 16 = 1 ∧
  w Y 5 = 0 ∧ w Y 15 = 0 ∧ w Y 18 = 0 ∧
  w Y 0+w Y 3+w Y 5+w Y 7+w Y 8+w Y 9+w Y 11+w Y 13+w Y 14+w Y 15+w Y 17+w Y 18+w Y 19+w Y 20+w Y 21 = 9

set_option maxHeartbeats 3000000 in
theorem fixed (h : CutRules Y) (mem : ∀ i, Y i ∈ model9) : Fixed Y := by
  have tot := sum20 mem [(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(1,19),(1,20),(1,21)] (by decide +kernel)
  have l0 := capacity mem h ⟨0,1,1,![0,0,2],![![],![],![]],[![]]⟩ 2 [(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l1 := capacity mem h ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩ 2 [(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l2 := capacity mem h ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩ 2 [(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l3 := capacity mem h ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩ 2 [(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l4 := capacity mem h ⟨1,1,1,![0,0,1],![![0],![1],![0]],[![0],![1],![2]]⟩ 4 [(1,1),(1,4),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l5 := capacity mem h ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩ 4 [(1,1),(1,10),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l6 := capacity mem h ⟨1,1,1,![0,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩ 4 [(1,2),(1,4),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l7 := capacity mem h ⟨1,1,1,![0,0,2],![![1],![1],![-1]],[![0],![1],![2]]⟩ 4 [(1,2),(1,12),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l8 := capacity mem h ⟨1,1,1,![0,2,1],![![1],![-1],![0]],[![0],![1],![2]]⟩ 4 [(1,6),(1,12),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l9 := capacity mem h ⟨1,1,1,![0,0,2],![![1],![0],![-1]],[![0],![1],![2]]⟩ 4 [(1,2),(1,10),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l10 := capacity mem h ⟨2,1,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![-4,0],![0,-1],![-1,-1],![-2,-1],![-3,-1],![0,-2],![-1,-2],![-2,-2],![0,-3],![-1,-3],![0,-4]]⟩ 9 [(1,0),(1,3),(1,5),(1,7),(1,8),(1,9),(1,11),(1,13),(1,14),(1,15),(1,17),(1,18),(1,19),(1,20),(1,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u := nonneg Y 5
  have v := nonneg Y 15
  have t := nonneg Y 18
  simp only [dot,one_mul,add_zero,← add_assoc] at *
  unfold Fixed
  omega

assert_kernel_only fixed
end Zakharov.Family.LiftZ
