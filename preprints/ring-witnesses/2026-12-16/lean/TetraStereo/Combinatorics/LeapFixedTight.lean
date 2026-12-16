import TetraStereo.Combinatorics.LeapFixedParity

/-!
# How many vertices attain their parity minimum?

Every vertex exceeding its individual lower bound costs at least two
extra edges. Subtract this possible loss and truncate the remaining
class to a proper subset of the vertices on that side.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed

open Finset Sparse

variable {m p q d r : ℕ} {L : Fin m → Fin p} {R : Fin m → Fin q}

def number (p i r : ℕ) := if r = 1 then i else p-i

def tight (L : Fin m → Fin p) (f : ℕ → ℕ) (r : ℕ) :=
  univ.filter fun i => deg L i%2 = r ∧ deg L i = f r

def keep (p i m : ℕ) (f : ℕ → ℕ) (r : ℕ) :=
  min (p-1) (number p i r - (m - load p i f)/2)

theorem number_eq (L : Fin m → Fin p) (hr : r ≤ 1) :
    (univ.filter fun i => deg L i%2 = r).card = number p (odds L) r := by
  unfold number
  split
  next h => subst r; rfl
  next h =>
    have z := card_filter_add_card_filter_not (s := univ) (fun i => deg L i%2 = 1)
    rw [card_univ,Fintype.card_fin] at z
    have e : (univ.filter fun i => deg L i%2 = r) =
        (univ.filter fun i => ¬ deg L i%2 = 1) := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      omega
    rw [e]
    unfold odds
    omega

theorem floor_parity (m d q j : ℕ) (hr : r ≤ 1) :
    floorDeg m d q j r % 2 = r := by
  unfold floorDeg
  omega

theorem tight_bound (L : Fin m → Fin p) (f : ℕ → ℕ)
    (weak : ∀ i, f (deg L i%2) ≤ deg L i) (hr : r ≤ 1) (par : f r%2 = r) :
    keep p (odds L) m f r ≤ (tight L f r).card := by
  have charge (i : Fin p) :
      f (deg L i%2) + 2*(if deg L i%2 = r then 1 else 0) ≤
      deg L i + 2*(if deg L i%2 = r ∧ deg L i = f r then 1 else 0) := by
    have a := weak i
    by_cases e : deg L i%2 = r
    · rw [e] at a ⊢
      split <;> split <;> omega
    rw [if_neg e,if_neg (fun h => e h.1)]
    omega
  have b := sum_le_sum (s := univ) fun i _ => charge i
  rw [sum_add_distrib,sum_add_distrib,load_sum,total,← mul_sum,← mul_sum,
    sum_boole,sum_boole,Nat.cast_id,Nat.cast_id,number_eq L hr] at b
  unfold tight keep
  omega

theorem choose_tight (h : Separates d L R) (hp : 1 < p) (hq : q = 5 ∨ q = 7)
    (hr : r ≤ 1) (pos : 0 < keep p (odds L) m (floorDeg m d q (odds R)) r) :
    ∃ A, Proper A ∧ A.card = keep p (odds L) m (floorDeg m d q (odds R)) r ∧
      ∀ i ∈ A, deg L i = floorDeg m d q (odds R) r := by
  have bound := tight_bound L _ (floor_le h hp hq) hr (floor_parity _ _ _ _ hr)
  obtain ⟨A,sub,c⟩ := exists_subset_card_eq bound
  refine ⟨A,⟨card_pos.mp (by rw [c]; exact pos),?_⟩,c,fun i hi => (mem_filter.mp (sub hi)).2.2⟩
  intro eq
  rw [eq,card_univ,Fintype.card_fin] at c
  unfold keep at c
  omega

assert_kernel_only number_eq
assert_kernel_only floor_parity
assert_kernel_only tight_bound
assert_kernel_only choose_tight

end TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed
