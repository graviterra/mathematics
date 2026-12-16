import TetraStereo.Combinatorics.UniversalRecoverSparseMany

/-! # Rigidity at the one-reading saving threshold -/
namespace TetraStereo.Combinatorics.Universal.Recover.Sparse
open Finset

variable {m p q d : ℕ} {L : Fin m → Fin p} {R : Fin m → Fin q}

variable {r : ℕ}

/-- A row can lose at most one reading. A second loss would consume
another q−2 units of slack when only a single unit remains. -/
theorem row_min (h : Separates d L R) (hp : 2 ≤ p) (hq : 4 ≤ q)
    (target : d + 1 = r * (p + q - 2)) (budget : m + 1 = p*q*r) (i : Fin p) :
    q*r ≤ deg L i + 1 := by
  have a := (row_bound h hp (by omega) i).1
  have b := slack_balance (by omega : 2 ≤ q) target (deg L i)
  by_contra! bad
  have c : (q-2)*(deg L i + 1 + 1) ≤ (q-2)*(q*r) := Nat.mul_le_mul_left _ bad
  rw [Nat.mul_add _ (deg L i + 1),Nat.mul_one] at c
  omega

theorem scale_target (hq : 2 ≤ q) (target : d + 1 = r * (p + q - 2)) :
    d + 1 + 2*r = p*r + q*r := by
  rw [target,Nat.mul_comm 2 r,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  ring

/-- Fix any deficient row. Every deficient column costs at least one
unit of its slack by parity. Hence the total shortfall of the columns
is at most one, which rules out surplus columns. -/
theorem col_max (h : Separates d L R) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (target : d + 1 = r * (p + q - 2)) (budget : m + 1 = p*q*r) (j : Fin q) :
    deg R j ≤ p*r := by
  obtain ⟨i,hi⟩ := exists_light L (s := q*r) (by rw [← Nat.mul_assoc]; omega)
  have low := row_min h (by omega) hq target budget i
  have balance := slack_balance (by omega : 2 ≤ q) target (deg L i)
  rw [show deg L i + 1 = q*r by omega] at balance
  have scale := scale_target (by omega : 2 ≤ q) target
  let δ (k : Fin q) := if deg R k < p*r then 1 else 0
  have min_col (k : Fin q) : p*r ≤ deg R k + δ k := by
    have a := row_min h.symm (r := r) (by omega) hp
      (by rwa [Nat.add_comm q p]) (by rwa [Nat.mul_comm q]) k
    unfold δ
    split <;> omega
  have slack (k : Fin q) :
      d + 2*(fiber R k ∩ fiber L i).card + δ k ≤ deg L i + deg R k := by
    rw [inter_comm]
    have a := h.pair (by omega) (by omega) i k
    have b := min_col k
    unfold δ at b ⊢
    split <;> split at b <;> omega
  have sum := sum_le_sum (s := univ) (fun k _ => slack k)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,block_sum,total] at sum
  change q*d + 2*deg L i + (∑ k, δ k) ≤ q*deg L i + m at sum
  by_contra! bad
  have b := sum_lt_sum (s := univ) (fun k _ => min_col k)
    ⟨j,mem_univ _,show p*r < deg R j + δ j by omega⟩
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,total] at b
  rw [← Nat.mul_assoc,Nat.mul_comm q p] at b
  omega

/-- Every schedule using exactly one fewer reading than a uniform
grid, while retaining all but one unit of its distance, has exactly
the same residue-pair counts as deleting one edge from that grid.
Repetition is allowed. The conclusion concerns joint counts, not the
identities of readings producing each pair. -/
theorem rigid (h : Separates d L R) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (target : d + 1 = r * (p + q - 2)) (budget : m + 1 = p*q*r) :
    ∃ i₀ j₀, ∀ i j, (fiber L i ∩ fiber R j).card +
      (if (i,j) = (i₀,j₀) then 1 else 0) = r := by
  obtain ⟨i₀,hi⟩ := exists_light L (s := q*r) (by rw [← Nat.mul_assoc]; omega)
  obtain ⟨j₀,hj⟩ := exists_light R (s := p*r) (by rw [← Nat.mul_assoc,Nat.mul_comm q]; omega)
  have scale := scale_target (by omega : 2 ≤ q) target
  let c (z : Fin p × Fin q) := (fiber L z.1 ∩ fiber R z.2).card
  let f (z : Fin p × Fin q) := c z + (if z = (i₀,j₀) then 1 else 0)
  have ub (z : Fin p × Fin q) : f z ≤ r := by
    obtain ⟨i,j⟩ := z
    have a := col_max h.symm hq hp (r := r)
      (by rwa [Nat.add_comm q p]) (by rwa [Nat.mul_comm q]) i
    have b := col_max h hp hq target budget j
    have e := h.pair (by omega) (by omega) i j
    simp only [f,c,Prod.mk.injEq]
    split
    · next eq => obtain ⟨rfl,rfl⟩ := eq; omega
    · omega
  have tot : ∑ z, c z = m := by
    let P (x : Fin m) := (L x,R x)
    have cell (z : Fin p × Fin q) : c z = (univ.filter fun x => P x = z).card := by
      unfold c
      congr 1
      ext
      simp [mem_fiber,P,Prod.ext_iff]
    simp only [cell]
    simpa using sum_card_fiberwise_eq_card_filter univ univ P
  refine ⟨i₀,j₀,fun i j => (ub (i,j)).antisymm ?_⟩
  by_contra! bad
  have b := sum_lt_sum (s := univ) (fun z _ => ub z)
    ⟨(i,j),mem_univ _,show f (i,j) < r from bad⟩
  simp [f,sum_add_distrib,tot] at b
  omega

theorem rigid_209 {L : Fin 209 → Fin 5} {R : Fin 209 → Fin 7} (h : Separates 59 L R) :
    ∃ i₀ j₀, ∀ i j, (fiber L i ∩ fiber R j).card +
      (if (i,j) = (i₀,j₀) then 1 else 0) = 6 :=
  rigid h (by decide) (by decide) (by decide) (by decide)

/-- Two differently labelled rows disagree with any given column at
least once between them. Every other row meets at least one disagreeing
column. This count works for any alphabet with decidable equality. -/
theorem grid_distance {α : Type*} [DecidableEq α] {u : Fin p → α} {v : Fin q → α}
    (varU : ∃ i j, u i ≠ u j) (varV : ∃ i j, v i ≠ v j) :
    p + q - 2 ≤ (univ.filter fun z : Fin p × Fin q => u z.1 ≠ v z.2).card := by
  obtain ⟨i,i',ne⟩ := varU
  obtain ⟨j,j',nj⟩ := varV
  let f (k : Fin p) := (univ.filter fun l => u k ≠ v l).card
  have rows : q ≤ f i + f i' := by
    have hit (l : Fin q) : 1 ≤ (if u i ≠ v l then 1 else 0) + (if u i' ≠ v l then 1 else 0) := by
      by_cases a : u i = v l
      · have b := ne.symm.trans_eq a
        simp [a,b]
      · simp [a]
    have b := sum_le_sum (s := univ) (fun l _ => hit l)
    simpa only [f,sum_add_distrib,← card_filter,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,mul_one] using b
  have other (k : Fin p) : 1 ≤ f k := by
    apply card_pos.mpr
    by_cases a : u k = v j
    · exact ⟨j',mem_filter.mpr ⟨mem_univ _,a.trans_ne nj⟩⟩
    · exact ⟨j,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  have lower (k : Fin p) : 1 + (if k = i then f i - 1 else 0) +
      (if k = i' then f i' - 1 else 0) ≤ f k := by
    have kpos := other k
    by_cases a : k = i
    · subst k
      rw [if_pos rfl,if_neg (show i ≠ i' from fun e => ne (congrArg u e))]
      omega
    simp only [if_neg a]
    split
    · next eq => subst k; omega
    · omega
  have total_rows := sum_le_sum (s := univ) (fun k _ => lower k)
  simp [sum_add_distrib] at total_rows
  rw [card_filter,Fintype.sum_prod_type]
  change p + q - 2 ≤ ∑ k, ∑ l, if u k ≠ v l then 1 else 0
  simp only [← card_filter]
  change p + q - 2 ≤ ∑ k, f k
  omega

/-- The joint histogram of a punctured grid suffices, irrespective of
which readings contribute its entries. -/
theorem of_grid (target : d + 1 = r * (p + q - 2))
    (grid : ∃ i₀ j₀, ∀ i j, (fiber L i ∩ fiber R j).card +
      (if (i,j) = (i₀,j₀) then 1 else 0) = r) : Separates d L R := by
  obtain ⟨i₀,j₀,entry⟩ := grid
  intro u v varU varV
  let S := univ.filter fun z : Fin p × Fin q => u z.1 ≠ v z.2
  let P (x : Fin m) := (L x,R x)
  have cell (z : Fin p × Fin q) :
      (univ.filter fun x => P x = z).card + (if z = (i₀,j₀) then 1 else 0) = r := by
    obtain ⟨i,j⟩ := z
    have eq : (univ.filter fun x => P x = (i,j)) = fiber L i ∩ fiber R j := by
      ext
      simp [P,mem_fiber]
    rw [eq]
    exact entry i j
  have s := sum_congr (s₁ := S) rfl (fun z _ => cell z)
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter univ S P,sum_ite_eq',sum_const,
    nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at s
  have eq : (univ.filter fun x => P x ∈ S) = (univ.filter fun x => u (L x) ≠ v (R x)) := by
    ext
    simp [S,P]
  rw [eq] at s
  have b : r * (p+q-2) ≤ r*S.card := Nat.mul_le_mul_left _ (grid_distance varU varV)
  split at s <;> omega

/-- Exact classification for the two specified families. Other pairs of
candidate periods require their own distance tests. -/
theorem rigid_iff (hp : 4 ≤ p) (hq : 4 ≤ q)
    (target : d + 1 = r * (p + q - 2)) (budget : m + 1 = p*q*r) :
    Separates d L R ↔ ∃ i₀ j₀, ∀ i j, (fiber L i ∩ fiber R j).card +
      (if (i,j) = (i₀,j₀) then 1 else 0) = r :=
  ⟨fun h => rigid h hp hq target budget, of_grid target⟩

theorem rigid_209_iff {L : Fin 209 → Fin 5} {R : Fin 209 → Fin 7} :
    Separates 59 L R ↔ ∃ i₀ j₀, ∀ i j, (fiber L i ∩ fiber R j).card +
      (if (i,j) = (i₀,j₀) then 1 else 0) = 6 :=
  rigid_iff (by decide) (by decide) (by decide) (by decide)

assert_kernel_only row_min
assert_kernel_only scale_target
assert_kernel_only col_max
assert_kernel_only rigid
assert_kernel_only rigid_209
assert_kernel_only grid_distance
assert_kernel_only of_grid
assert_kernel_only rigid_iff
assert_kernel_only rigid_209_iff
end TetraStereo.Combinatorics.Universal.Recover.Sparse
