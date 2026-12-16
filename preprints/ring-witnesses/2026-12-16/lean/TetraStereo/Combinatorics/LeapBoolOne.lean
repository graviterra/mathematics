import TetraStereo.Combinatorics.LeapBoolFibres

/-! # One pair and the capacity of the all-primes class -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

theorem full_capacity (n : ℕ) : capacity n n.primeFactors = blocks n - 1 := by
  simp [capacity,blocks]

theorem full_count (hn : 0 < n) : (codesFor n n.primeFactors).card = blocks n - 1 := by
  rw [card_codesFor hn (Subset.refl _),full_capacity]

theorem proper_gain (hn : 0 < n) {D : Finset ℕ} (sub : D ⊆ n.primeFactors)
    (ne : D ≠ n.primeFactors) : blocks n ≤ capacity n D := by
  obtain ⟨q,hq,no⟩ := exists_of_ssubset (show D ⊂ n.primeFactors from
    ⟨sub,fun s => ne (Subset.antisymm sub s)⟩)
  exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt
    (prime_of_mem_primeFactors hq).one_lt)).trans (cap_miss hn hq no)

def oneBound (d n : ℕ) : Prop :=
  d < n.primeFactors.card ∨ d = n.primeFactors.card ∧ 3 ≤ blocks n

theorem one_lower (h : Robust 1 d n) : oneBound d n := by
  have bound : d ≤ n.primeFactors.card := by simpa using lower (by decide) h
  rcases bound.eq_or_lt with e|lt
  · refine Or.inr ⟨e,?_⟩
    obtain ⟨k,ok,a⟩ := h.2 (fun _ => True)
    have all (l : Label 1) : k l ∈ codesFor n n.primeFactors := by
      let x : Word 1 := fun _ => l.2
      have sub : hits n k x ⊆ support n (k l) := by
        intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2 l.1⟩
      exact mem_codesFor.mpr ⟨(ok.2 l).1,(ok.2 l).2,
        eq_of_subset_of_card_le (filter_subset _ _)
          (e.ge.trans (((a x).1 trivial).trans (card_le_card sub)))⟩
    have c : (univ : Finset (Label 1)).card ≤ (codesFor n n.primeFactors).card :=
      card_le_card_of_injOn k (fun l _ => all l) ok.1.injOn
    rw [full_count (show 0 < n from lt_of_lt_of_le (by decide) h.1)] at c
    simp [Label] at c
    omega
  exact Or.inl lt

theorem one_large (hd : 0 < d) (h : oneBound d n) : 3 ≤ n := by
  rcases h with lt|⟨e,h⟩
  · exact (product_large (r := 2) (by decide)).trans
      ((least_product (by decide : 0 < 2)).2 (show 2 ≤ n.primeFactors.card by omega))
  have p : 0 < ∏ q ∈ n.primeFactors, q := prod_pos fun _ a => pos_of_mem_primeFactors a
  exact (h.trans (Nat.le_mul_of_pos_right _ p)).trans (Nat.div_mul_le_self _ _)

theorem one_upper (hd : 0 < d) (h : oneBound d n) : Exact 1 d n := by
  have hn := one_large hd h
  have np : 0 < n := by omega
  refine ⟨hn,fun g hg => ?_⟩
  let i : Fin 1 := 0
  have sz : (univ : Finset (Fibre i d)).card = d := by
    rw [Finset.card_univ,fibre_size];simp
  rcases h with lt|⟨eq,cap⟩
  · exact slack (by decide) np _ (line i g) univ (line_count i g hg) (sz.trans_lt lt)
      (by omega)
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := ↥(univ : Finset (Fibre i d))) (s := n.primeFactors)
    (by rw [Fintype.card_coe,sz,eq])
  refine compile (by decide) np g (line i g) univ (line_count i g hg)
    e (fun u => he ⟨u,rfl⟩) ?_
  intro f sub _ l
  apply le_trans (card_le_univ _)
  simp only [Label,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,one_mul]
  by_cases a : f l = n.primeFactors
  · rw [a,full_capacity];omega
  exact (show 2 ≤ blocks n by omega).trans (proper_gain np (sub _) a)

theorem one_iff (hd : 0 < d) : Exact 1 d n ↔ oneBound d n :=
  ⟨fun h => one_lower (exact_robust h),one_upper hd⟩

theorem robust_one_iff (hd : 0 < d) : Robust 1 d n ↔ oneBound d n :=
  ⟨one_lower,fun h => exact_robust (one_upper hd h)⟩

theorem first_rad (d : ℕ) : (∏ p ∈ (firstProduct d).primeFactors, p) = firstProduct d := by
  rw [firstProduct_factors,prod_image (nth_strictMono infinite_setOf_prime).injective.injOn]
  rfl

theorem least_one (hd : 0 < d) : IsLeast {n | Exact 1 d n} (3 * firstProduct d) := by
  constructor
  · apply one_upper hd
    let a := firstProduct d
    have hp : 0 < a := firstProduct_pos d
    have sub : a.primeFactors ⊆ (3*a).primeFactors :=
      primeFactors_mono (dvd_mul_left _ _) (by omega)
    have sz : a.primeFactors.card = d := firstProduct_card d
    rcases (sz.ge.trans (card_le_card sub)).eq_or_lt with e|l
    · refine Or.inr ⟨e,?_⟩
      change 3 ≤ blocks (3*a)
      have eq := eq_of_subset_of_card_le sub (e.ge.trans sz.ge)
      unfold blocks
      rw [← eq,first_rad,Nat.mul_div_cancel _ hp]
    exact Or.inl l
  intro n hn
  have h := (one_iff hd).mp hn
  rcases h with l|⟨e,c⟩
  · have q : 3 ≤ nth Nat.Prime d :=
      (show 3 ≤ nth Nat.Prime 1 by simp).trans ((nth_strictMono infinite_setOf_prime).monotone hd)
    have a : firstProduct (d+1) ≤ n := (least_product (by omega : 0 < d+1)).2 l
    rw [firstProduct,prod_range_succ,mul_comm] at a
    exact (Nat.mul_le_mul_right (firstProduct d) q).trans a
  have z := firstProduct_le (s := n.primeFactors)
    (fun _ h => prime_of_mem_primeFactors h) e.le
  exact (Nat.mul_le_mul c z).trans (Nat.div_mul_le_self _ _)

assert_kernel_only full_count
assert_kernel_only proper_gain
assert_kernel_only one_iff
assert_kernel_only robust_one_iff
assert_kernel_only least_one

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
