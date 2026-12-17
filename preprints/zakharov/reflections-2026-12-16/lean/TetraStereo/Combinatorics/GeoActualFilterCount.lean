import TetraStereo.Combinatorics.GeoActualShadow

/-!
# Occupancy equations, capacity inequalities and moment congruences

A list of integer coefficients describes a linear form on the site
populations. Each intended identity is checked on every model site.
Linearity then transports the identity to any array of 19 labels.
-/
namespace Zakharov.Family.ModelFilter
open Finset Ten Cover

abbrev Form := List (ℤ × ℕ)
def dot (x : ℕ → ℤ) : Form → ℤ
  | [] => 0
  | (a,k)::l => a*x k + dot x l

def ind (s : Sites) (p : Point) (k : ℕ) : ℤ :=
  if p = s[k]?.getD 0 then 1 else 0

abbrev Data := Configuration (Fin 19) 3
def counts (s : Sites) (Y : Data) (k : ℕ) := ∑ i, ind s (Y i) k

def matchRow (s : Sites) (l : Form) (v : Point → ℤ) :=
  s.all fun p => decide (dot (ind s p) l = v p)

variable {Y : Data} {s : Sites}

theorem nonneg (s : Sites) (Y : Data) (k : ℕ) : 0 ≤ counts s Y k := by
  exact sum_nonneg fun i _ => by unfold ind;split <;> decide

theorem equation (mem : ∀ i, Y i ∈ s) (l : Form) (v : Point → ℤ) (eq : matchRow s l v) :
    dot (counts s Y) l = ∑ i, v (Y i) := by
  have e : dot (counts s Y) l = ∑ i, dot (ind s (Y i)) l := by
    clear eq
    induction l with
    | nil => simp [dot]
    | cons p l ih =>
      obtain ⟨a,k⟩ := p
      simp only [dot,sum_add_distrib,ih,counts,mul_sum]
  rw [e]
  exact sum_congr rfl fun i _ =>
    of_decide_eq_true (List.all_eq_true.mp eq _ (mem i))

theorem sum19 (mem : ∀ i, Y i ∈ s) (l : Form)
    (eq : matchRow s l (fun _ => 1)) : dot (counts s Y) l = 19 := by
  simpa using equation mem l _ eq

theorem capacity (mem : ∀ i, Y i ∈ s) (h : CutRules Y) (t : Ticket)
    (k : ℤ) (l : Form) (ht : t.good) (price : (FourCover.cap t : ℤ) = k)
    (eq : matchRow s l (fun p => if t.hit p then 1 else 0)) :
    dot (counts s Y) l ≤ k := by
  rw [equation mem _ _ eq,← price,Finset.sum_boole]
  exact_mod_cast h.1 t ht

def inPlane (v : Fin 3 → ℤ) (c : ℤ) (p : Point) := (∑ j, v j * p j) = c
instance (v : Fin 3 → ℤ) (c : ℤ) (p : Point) : Decidable (inPlane v c p) := by
  unfold inPlane
  infer_instance

theorem moment (mem : ∀ i, Y i ∈ s) (h : CutRules Y)
    (v : Fin 3 → ℤ) (c : ℤ) (j : Fin 3) (pop val : Form)
    (eq : matchRow s pop (fun p => if inPlane v c p then 1 else 0))
    (eq' : matchRow s val (fun p => if inPlane v c p then p j else 0))
    (nine : dot (counts s Y) pop = 9) : (3:ℤ) ∣ dot (counts s Y) val := by
  rw [equation mem _ _ eq,Finset.sum_boole] at nine
  rw [equation mem _ _ eq',← sum_filter]
  have size : #(univ.filter fun i => inPlane v c (Y i)) = 9 := by omega
  have away : ∃ i, ∑ k, v k * Y i k ≠ c := by
    by_contra! all
    simp [inPlane,all] at size
  exact (h.2 v c away).2 size j

assert_kernel_only capacity
assert_kernel_only moment
end Zakharov.Family.ModelFilter
