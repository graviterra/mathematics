import TetraStereo.Combinatorics.LeapBoolCorner

/-! # Completing the four-label square and the periods six and twelve -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

theorem table_fit (hn : 0 < n) (h : 2 ≤ blocks n) {p q : ℕ}
    (eq : n.primeFactors = {p,q}) (lt : p < q) (M : Label 2 → Mask)
    (cap : ∀ l, (univ.filter fun m => M m = M l).card ≤ budget (M l)) :
    Programs n (fun x : Word 2 => overlap (M (0,x 0)) (M (1,x 1))) := by
  let f := decode p q ∘ M
  have sub (l) : f l ⊆ n.primeFactors := by rw [eq];exact filter_subset _ _
  have ok (l) : (univ.filter fun m => f m = f l).card ≤ capacity n (f l) := by
    simpa [f,(decode_inj lt.ne).eq_iff] using (cap l).trans (mask_budget hn h eq lt (M l))
  obtain ⟨k,hk,s⟩ := assignLabels hn f sub ok
  have div₁ (l) : p ∣ k l ↔ (M l).1 = true := by
    have a : p ∈ support n (k l) ↔ p ∣ k l := by simp [support,eq]
    rw [← a,s]
    exact decode_left _ _ _
  have div₂ (l) : q ∣ k l ↔ (M l).2 = true := by
    have a : q ∈ support n (k l) ↔ q ∣ k l := by simp [support,eq]
    rw [← a,s]
    exact decode_right lt.ne _
  refine ⟨k,hk,fun x => ?_⟩
  have split (r : ℕ) : (∀ i, r ∣ k (i,x i)) ↔ r ∣ k (0,x 0) ∧ r ∣ k (1,x 1) := by
    refine ⟨fun h => ⟨h 0,h 1⟩,fun h i => ?_⟩
    rcases coord i with rfl|rfl
    · exact h.1
    exact h.2
  have bool (a c : Bool) : (if a = true ∧ c = true then 1 else 0) = (a && c).toNat := by
    cases a <;> cases c <;> rfl
  unfold hits
  rw [card_filter,eq,sum_pair lt.ne]
  simp only [split]
  simp only [div₁,div₂,bool,overlap]

theorem corner_upper (h : cornerBound n) : Exact 2 1 n := by
  have hn := (product_large (r := 2) (by decide)).trans
    ((least_product (by decide : 0 < 2)).2 (show 2 ≤ n.primeFactors.card by
      unfold cornerBound at h;omega))
  have np : 0 < n := by omega
  refine ⟨hn,fun g hg => ?_⟩
  rcases h with big|⟨sz,cap⟩
  · exact slack (by decide) np g (square g) univ (square_count g hg) (by simpa using big) big
  obtain ⟨p,q,eq,lt⟩ : ∃ p q, n.primeFactors = {p,q} ∧ p < q := by
    obtain ⟨a,c,ne,eq⟩ := card_eq_two.mp sz
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨a,c,eq,l⟩
    exact ⟨c,a,eq.trans (pair_comm _ _),l⟩
  let B (x y : Bool) := decide (g (pair x y) = 1)
  let M := masks (B false false) (B false true) (B true false) (B true true)
  have t := table (B false false) (B false true) (B true false) (B true true)
  have e : (fun x : Word 2 => overlap (M (0,x 0)) (M (1,x 1))) = g := by
    funext x
    have z : (B (x 0) (x 1)).toNat = g x := by
      by_cases a : g x = 1
      · simp [B,pair_ext,a]
      have u : g x = 0 := by have := hg x;omega
      simp [B,pair_ext,u]
    rw [← z]
    unfold M
    rw [t.2]
    cases x 0 <;> cases x 1 <;> rfl
  exact e ▸ table_fit np cap eq lt M t.1

theorem corner_iff : Exact 2 1 n ↔ cornerBound n :=
  ⟨fun h => corner_lower (exact_robust h),corner_upper⟩

theorem robust_corner_iff : Robust 2 1 n ↔ cornerBound n :=
  ⟨corner_lower,fun h => exact_robust (corner_upper h)⟩

theorem least_corner : IsLeast {n | Exact 2 1 n} 12 := by
  constructor
  · apply corner_upper
    right
    have eq : (12 : ℕ).primeFactors = {2,3} := by
      rw [show 12 = 2*2*3 by decide,primeFactors_mul (by decide) (by decide),
        primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,
        Nat.prime_three.primeFactors]
      decide
    unfold blocks
    rw [eq]
    decide
  intro n h
  rcases corner_iff.mp h with l|⟨eq,c⟩
  · have a : firstProduct 3 ≤ n := (least_product (by decide : 0 < 3)).2 l
    rw [firstProduct_three] at a
    omega
  have z := firstProduct_le (s := n.primeFactors)
    (fun _ h => prime_of_mem_primeFactors h) eq.ge
  rw [firstProduct_two] at z
  exact (Nat.mul_le_mul c z).trans (Nat.div_mul_le_self _ _)

theorem least_pair : IsLeast {n | Exact 1 1 n} 6 := by
  have e : firstProduct 1 = 2 := by simp [firstProduct]
  simpa [e] using least_one (d := 1) (by decide)

assert_kernel_only table_fit
assert_kernel_only corner_upper
assert_kernel_only corner_iff
assert_kernel_only robust_corner_iff
assert_kernel_only least_pair
assert_kernel_only least_corner

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
