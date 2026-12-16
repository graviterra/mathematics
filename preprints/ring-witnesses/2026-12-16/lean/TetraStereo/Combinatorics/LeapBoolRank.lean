import TetraStereo.Combinatorics.LeapBoolExtreme
import TetraStereo.Combinatorics.LeapBoolOne

/-! # Extremal prime ranks with globally distinct shifts

The period may be chosen separately for the given Boolean table. Repeated
prime powers provide extra residues without increasing the prime count.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

variable {A B : Region b}

def projections (B : Region b) (l : Label b) := ∃ y, B y ∧ y l.1 = l.2

/-- Closure under replacing any single coordinate is exactly a product of
the coordinate projections, as long as there is at least one coordinate. -/
theorem box_iff (hb : 0 < b) (h : Box B) (x : Word b) :
    B x ↔ ∀ i, projections B (i,x i) := by
  refine ⟨fun a i => ⟨x,a,rfl⟩,fun a => ?_⟩
  have fill (s : Finset (Fin b)) : ∃ y, B y ∧ ∀ i ∈ s, y i = x i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨y,hy,_⟩ := a ⟨0,hb⟩
      exact ⟨y,hy,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz,eq⟩ := a i
      obtain ⟨y,hy,p⟩ := ih
      refine ⟨put y i (z i),h y z hy hz i,fun j hj => ?_⟩
      by_cases e : j = i
      · subst j
        exact (put_self _ _ _).trans eq
      simpa [put,e] using p j ((mem_insert.mp hj).resolve_left e)
  obtain ⟨y,hy,a⟩ := fill univ
  exact (funext fun i => a i (mem_univ _)) ▸ hy

open scoped Classical in
noncomputable def targetCount (A : Region b) (d : ℕ) (x : Word b) : ℕ :=
  if A x then d else 0

def repeatBox (S : Finset (Region b)) (u : ↥S × Fin d) (l : Label b) :=
  projections u.1.val l

theorem repeat_count (hb : 0 < b) (S : Finset (Region b))
    (box : ∀ B ∈ S, Box B) (cover : ∀ x, A x ↔ ∃ B ∈ S, B x)
    (uniq : ∀ B ∈ S, ∀ C ∈ S, ∀ x, B x → C x → B = C) (x : Word b) :
    (rows (repeatBox S : ↥S × Fin d → _) univ x).card = targetCount A d x := by
  classical
  have ok (u : ↥S × Fin d) : Covers (repeatBox S) u x ↔ u.1.val x :=
    (box_iff hb (box _ u.1.property) x).symm
  by_cases e : A x
  · rw [targetCount,if_pos e]
    obtain ⟨B,hB,bx⟩ := (cover x).mp e
    apply card_eq_of_bijective (fun j h => (⟨B,hB⟩,⟨j,h⟩))
    · rintro ⟨⟨C,hC⟩,t⟩ h
      have eq : B = C := uniq B hB C hC x bx ((ok _).mp (mem_filter.mp h).2)
      exact ⟨t.val,t.isLt,Prod.ext (Subtype.ext eq) rfl⟩
    · intro a h
      exact mem_filter.mpr ⟨mem_univ _,(ok _).mpr bx⟩
    intro a c ha hc eq
    exact congrArg (fun u : ↥S × Fin d => u.2.val) eq
  rw [targetCount,if_neg e]
  apply Finset.card_eq_zero.mpr
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨u,hu⟩
  exact e ((cover x).mpr ⟨u.1.val,u.1.property,(ok u).mp (mem_filter.mp hu).2⟩)

/-- A sufficiently thick prime-power lift of a prescribed positive rank. -/
theorem lift_period (m : ℕ) (pos : 0 < m) (r : ℕ) :
    ∃ n : ℕ, 3 ≤ n ∧ n.primeFactors.card = m ∧ r < blocks n := by
  let a := firstProduct m
  have large : 2 ≤ a := by
    have z : firstProduct 1 ≤ a :=
      (least_product (by decide : 0 < 1)).2 (show 1 ≤ a.primeFactors.card by
        rw [firstProduct_card];exact pos)
    simpa [firstProduct] using z
  have size : r + 2 < a^(r+2) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left large _)
  refine ⟨a^(r+2+1),?_,?_,?_⟩
  · rw [pow_succ]
    exact (show 3 ≤ a^(r+2) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  · rw [primeFactors_pow _ (by omega),firstProduct_card]
  unfold blocks
  rw [primeFactors_pow _ (by omega),first_rad,pow_succ,Nat.mul_div_cancel _ (by omega : 0 < a)]
  omega

/-- Prime count varies independently of the residue capacity in this problem. -/
def ranks (P : ℕ → Prop) := {m : ℕ | ∃ n : ℕ, 3 ≤ n ∧ n.primeFactors.card = m ∧ P n}

def shields (A : Region b) (d n : ℕ) := ∃ k : Label b → ℕ, Legal n k ∧
  ∀ x, (A x → d ≤ (hits n k x).card) ∧ (¬ A x → hits n k x = ∅)

theorem program_shields (h : Programs n (targetCount A d)) : shields A d n := by
  classical
  obtain ⟨k,hk,a⟩ := h
  exact ⟨k,hk,fun x => ⟨fun e => by simp [a,targetCount,e],
    fun e => card_eq_zero.mp (by simp [a,targetCount,e])⟩⟩

theorem partition_rank (hb : 0 < b) {r m : ℕ} (pos : 0 < m)
    (le : r*d ≤ m) (pack : Packs A r) :
    m ∈ ranks (fun n => Programs n (targetCount A d)) := by
  classical
  obtain ⟨S,c,box,cover,uniq⟩ := pack
  obtain ⟨n,hn,hc,high⟩ := lift_period m pos (b*2)
  have np : 0 < n := by omega
  have sz : Fintype.card (↥S × Fin d) ≤ n.primeFactors.card := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,hc]
    exact (Nat.mul_le_mul_right _ c).trans le
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := ↥(univ : Finset (↥S × Fin d))) (s := n.primeFactors)
    (by rw [Fintype.card_coe,Finset.card_univ];exact sz)
  refine ⟨n,hn,hc,compile hb np _ (repeatBox S) univ (repeat_count hb S box cover uniq)
    e (fun u => he ⟨u,rfl⟩) ?_⟩
  intro f sub _ l
  apply le_trans (card_le_univ _)
  simp only [Label,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  by_cases eq : f l = n.primeFactors
  · rw [eq,full_capacity];omega
  exact high.le.trans (proper_gain np (sub _) eq)

theorem extreme_shields (hb : 0 < b) (h : Extreme A) (p : shields A d n) :
    2^(b-1)*d ≤ n.primeFactors.card := by
  obtain ⟨k,_,a⟩ := p
  let R (p : ℕ) (x : Word b) := ∀ i, p ∣ k (i,x i)
  have box (p) : Box (R p) := by
    intro x y px py i j
    by_cases e : j = i
    · subst j;rw [put_self];exact py i
    simpa [put,e] using px j
  have yes (p) (hp : p ∈ n.primeFactors) (x) (hx : R p x) : A x := by
    by_contra no
    have u : p ∈ hits n k x := mem_filter.mpr ⟨hp,hx⟩
    rw [(a x).2 no] at u
    exact notMem_empty _ u
  exact extreme_lower hb h n.primeFactors R (fun p _ => box p) yes (fun x => (a x).1)

theorem rank_sandwich (hb : 2 ≤ b) (hd : 0 < d) (A : Region b) (P : ℕ → Prop)
    (lo : ∀ n, Programs n (targetCount A d) → P n)
    (hi : ∀ n, P n → shields A d n) :
    IsLeast (ranks P) (2^(b-1)*d) ↔ Extreme A := by
  have bp : 0 < b := by omega
  have ge : 2 ≤ 2^(b-1)*d :=
    (show 2 ≤ 2^(b-1) from Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ b-1)).trans
      (Nat.le_mul_of_pos_right _ hd)
  have lift {r m} (pos : 0 < m) (le : r*d ≤ m) (pack : Packs A r) : m ∈ ranks P := by
    obtain ⟨n,hn,c,p⟩ := partition_rank bp pos le pack
    exact ⟨n,hn,c,lo n p⟩
  constructor
  · intro least
    by_contra no
    have dec := Nat.mul_lt_mul_of_pos_right
      (show 2^(b-1)-1 < 2^(b-1) by have := Nat.two_pow_pos (b-1); omega) hd
    have := least.2 (lift (by omega : 0 < 2^(b-1)*d-1) (by omega : (2^(b-1)-1)*d ≤ 2^(b-1)*d-1)
      (save_unless_extreme no))
    omega
  intro h
  refine ⟨lift (by omega) le_rfl (universal_partition bp A),?_⟩
  rintro m ⟨n,_,rfl,p⟩
  exact extreme_shields bp h (hi n p)

theorem exact_extremizers (hb : 2 ≤ b) (hd : 0 < d) (A : Region b) :
    IsLeast (ranks (fun n => Programs n (targetCount A d))) (2^(b-1)*d) ↔ Extreme A :=
  rank_sandwich hb hd A _ (fun _ h => h) (fun _ => program_shields)

theorem robust_extremizers (hb : 2 ≤ b) (hd : 0 < d) (A : Region b) :
    IsLeast (ranks (shields A d)) (2^(b-1)*d) ↔ Extreme A :=
  rank_sandwich hb hd A _ (fun _ => program_shields) (fun _ h => h)

assert_kernel_only box_iff
assert_kernel_only repeat_count
assert_kernel_only lift_period
assert_kernel_only partition_rank
assert_kernel_only extreme_shields
assert_kernel_only rank_sandwich
assert_kernel_only exact_extremizers
assert_kernel_only robust_extremizers

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
