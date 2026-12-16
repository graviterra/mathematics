import TetraStereo.Combinatorics.LeapFixedCost

/-!
# Parity-sensitive singleton cuts in the 5 by 7 multigraph

Every cell must have enough disagreement. In cells whose degree sum has
the opposite parity to the required distance there is at least one unit
of compulsory slack. Sum first over a single row, then over each side.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed

open Finset Sparse

variable {m p q d : ℕ} {L : Fin m → Fin p} {R : Fin m → Fin q}

def odds (L : Fin m → Fin p) := (univ.filter fun i => deg L i % 2 = 1).card

theorem odd_count (L : Fin m → Fin p) : odds L ≤ p ∧ odds L % 2 = m % 2 := by
  have e (i : Fin p) : deg L i = 2 * (deg L i / 2) + if deg L i % 2 = 1 then 1 else 0 := by
    split <;> omega
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => e i)
  rw [total,sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id] at eq
  change m = 2 * _ + odds L at eq
  refine ⟨?_,by omega⟩
  unfold odds
  exact (card_filter_le _ _).trans (by simp)

def slack (d q j r : ℕ) := if r = d%2 then j else q-j

theorem slack_sum (R : Fin m → Fin q) (d a : ℕ) :
    (∑ j, if (a + deg R j)%2 = d%2 then 0 else 1) = slack d q (odds R) (a%2) := by
  unfold slack
  split
  next h =>
    have e (j : Fin q) :
        (if (a + deg R j)%2 = d%2 then 0 else 1) =
        if deg R j % 2 = 1 then 1 else 0 := by
      split <;> split <;> omega
    simp only [e,sum_boole,Nat.cast_id,odds]
  next h =>
    have e (j : Fin q) :
        (if (a + deg R j)%2 = d%2 then 0 else 1) =
        if ¬ deg R j % 2 = 1 then 1 else 0 := by
      split <;> split <;> omega
    have z := card_filter_add_card_filter_not (s := univ) (fun j => deg R j % 2 = 1)
    rw [card_univ,Fintype.card_fin] at z
    simp only [e,sum_boole,Nat.cast_id,odds]
    omega

theorem row_parity (h : Separates d L R) (hp : 1 < p) (hq : 1 < q) (i : Fin p) :
    q*d + 2*deg L i + slack d q (odds R) (deg L i%2) ≤ q*deg L i + m := by
  have cell (j : Fin q) : d + 2*(fiber L i ∩ fiber R j).card +
      (if (deg L i + deg R j)%2 = d%2 then 0 else 1) ≤ deg L i + deg R j := by
    have := h.pair hp hq i j
    split <;> omega
  have z := sum_le_sum (s := univ) (fun j _ => cell j)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,inter_comm (fiber L i),block_sum,total,slack_sum] at z
  exact z

/-- Smallest degree of parity r permitted by the summed inequality. -/
def floorDeg (m d q j r : ℕ) :=
  r + 2 * ((q*d + slack d q j r + (2*(q-2)-1) - (m + (q-2)*r)) / (2*(q-2)))

theorem floor_le (h : Separates d L R) (hp : 1 < p) (hq : q = 5 ∨ q = 7) (i : Fin p) :
    floorDeg m d q (odds R) (deg L i % 2) ≤ deg L i := by
  have a := row_parity h hp (by omega) i
  unfold floorDeg
  rcases hq with rfl|rfl <;> omega

def load (p i : ℕ) (f : ℕ → ℕ) := (p-i)*f 0 + i*f 1

theorem load_sum (L : Fin m → Fin p) (f : ℕ → ℕ) :
    ∑ i, f (deg L i%2) = load p (odds L) f := by
  have e (i : Fin p) : f (deg L i%2) = if deg L i%2 = 1 then f 1 else f 0 := by
    split
    next h => rw [h]
    next h => rw [show deg L i%2 = 0 by omega]
  have a := card_filter_add_card_filter_not (s := univ) (fun i => deg L i%2 = 1)
  rw [card_univ,Fintype.card_fin] at a
  have b : (univ.filter fun i => ¬ deg L i%2 = 1).card = p - odds L := by
    unfold odds; omega
  simp_rw [e]
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id,b,add_comm]
  rfl

theorem load_le (h : Separates d L R) (hp : 1 < p) (hq : q = 5 ∨ q = 7) :
    load p (odds L) (floorDeg m d q (odds R)) ≤ m := by
  have a := sum_le_sum (s := univ) (fun i _ => floor_le h hp hq i)
  rw [total,load_sum] at a
  exact a

/-- An arbitrary shorter design extends to the last excluded length.
The appended measurements need not be distinct. -/
theorem pad {t : ℕ} (h : Separates d L R) (le : m ≤ t) [NeZero p] [NeZero q] :
    ∃ A : Fin t → Fin p, ∃ B : Fin t → Fin q, Separates d A B := by
  let extend {a : ℕ} [NeZero a] (f : Fin m → Fin a) (x : Fin t) :=
    if e : x.val < m then f ⟨x.val,e⟩ else 0
  have same {a : ℕ} [NeZero a] (f : Fin m → Fin a) (x : Fin m) :
      extend f (Fin.castLE le x) = f x := by simp [extend,x.isLt]
  refine ⟨extend L,extend R,?_⟩
  intro u v hu hv
  refine (h u v hu hv).trans (card_le_card_of_injOn (Fin.castLE le) ?_
    (Fin.castLE_injective le).injOn)
  intro i hi
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,?_⟩)
  rw [same,same]
  exact (mem_filter.mp (mem_coe.mp hi)).2

assert_kernel_only odd_count
assert_kernel_only slack_sum
assert_kernel_only row_parity
assert_kernel_only floor_le
assert_kernel_only load_sum
assert_kernel_only load_le
assert_kernel_only pad

end TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed
