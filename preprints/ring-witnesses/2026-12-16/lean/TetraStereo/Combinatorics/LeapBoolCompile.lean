import TetraStereo.Combinatorics.LeapBoolLower

/-! # Assigning distinct nonzero shifts to incidences of subcubes -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

variable {I : Type}

def Covers (R : I → Label b → Prop) (u : I) (x : Word b) :=
  ∀ i, R u (i,x i)

open scoped Classical in
noncomputable def rows (R : I → Label b → Prop) (J : Finset I) (x : Word b) :=
  J.filter fun u => Covers R u x

def Separated (R : I → Label b → Prop) : Prop :=
  (∀ l, ∃ u, ¬ R u l) ∧
  ∀ l m, (∀ u, R u l ↔ R u m) → l = m

theorem assignLabels (hn : 0 < n) (f : Label b → Finset ℕ)
    (sub : ∀ l, f l ⊆ n.primeFactors)
    (cap : ∀ l, (univ.filter fun m => f m = f l).card ≤ capacity n (f l)) :
    ∃ k : Label b → ℕ, Legal n k ∧ ∀ l, support n (k l) = f l := by
  let e := (Fintype.equivFin (Label b)).symm
  obtain ⟨k,hk,h⟩ := (assign_iff hn (f ∘ e) (fun i => sub (e i))).mpr (by
    intro D _
    by_cases eq : ∃ l, f l = D
    · obtain ⟨l,rfl⟩ := eq
      exact (card_le_card_of_injOn e (fun i hi =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩) e.injective.injOn).trans (cap l)
    push Not at eq
    simp [eq])
  refine ⟨k ∘ e.symm,⟨hk.comp e.symm.injective,fun l => ⟨(h _).1,(h _).2.1⟩⟩,fun l => ?_⟩
  simpa using (h (e.symm l)).2.2

def blocks (n : ℕ) := n / ∏ p ∈ n.primeFactors, p

theorem blocks_pos (hn : 0 < n) : 0 < blocks n :=
  Nat.div_pos (Nat.le_of_dvd hn (prod_primeFactors_dvd n))
    (prod_pos fun _ h => pos_of_mem_primeFactors h)

theorem cap_miss (_hn : 0 < n) {D : Finset ℕ} {q : ℕ}
    (hq : q ∈ n.primeFactors) (miss : q ∉ D) : blocks n * (q-1) ≤ capacity n D := by
  have ne : D ≠ n.primeFactors := by rintro rfl; exact miss hq
  rw [capacity,if_neg ne,Nat.sub_zero]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_dvd (prod_pos fun p h => Nat.sub_pos_of_lt
    (prime_of_mem_primeFactors (mem_sdiff.mp h).1).one_lt)
  exact dvd_prod_of_mem _ (mem_sdiff.mpr ⟨hq,miss⟩)

theorem cap_one (hn : 0 < n) {D : Finset ℕ} {q : ℕ}
    (hq : q ∈ n.primeFactors) (miss : q ∉ D) : 1 ≤ capacity n D :=
  (Nat.mul_pos (blocks_pos hn)
    (Nat.sub_pos_of_lt (prime_of_mem_primeFactors hq).one_lt)).trans_le (cap_miss hn hq miss)

theorem spare_prime (h : b < n.primeFactors.card) :
    ∃ q ∈ n.primeFactors, b*2 < q := by
  by_contra! no
  have s : n.primeFactors.card ≤ (range b).card := by
    apply card_le_card_of_injOn (fun p => (p-1)/2)
    · intro p hp
      apply mem_range.mpr
      have := (prime_of_mem_primeFactors hp).two_le
      have := no p hp
      dsimp
      omega
    intro p hp q hq e
    have := (prime_of_mem_primeFactors hp).eq_two_or_odd
    have := (prime_of_mem_primeFactors hq).eq_two_or_odd
    have := (prime_of_mem_primeFactors hp).two_le
    have := (prime_of_mem_primeFactors hq).two_le
    dsimp at e
    omega
  rw [card_range] at s
  omega

theorem compile (hb : 0 < b) (hn : 0 < n) (g : Word b → ℕ)
    (R : I → Label b → Prop) (J : Finset I) (cnt : ∀ x, (rows R J x).card = g x)
    (e : ↥J ↪ ℕ) (prime : ∀ u, e u ∈ n.primeFactors)
    (ok : ∀ f : Label b → Finset ℕ, (∀ l, f l ⊆ n.primeFactors) →
      (∀ l p, p ∈ f l ↔ ∃ u : ↥J, e u = p ∧ R u.val l) →
      ∀ l, (univ.filter fun m => f m = f l).card ≤ capacity n (f l)) :
    Programs n g := by
  classical
  let f (l : Label b) := n.primeFactors.filter fun p => ∃ u : ↥J, e u = p ∧ R u.val l
  have sub (l) : f l ⊆ n.primeFactors := filter_subset _ _
  have inc (l p) : p ∈ f l ↔ ∃ u : ↥J, e u = p ∧ R u.val l := by
    refine ⟨fun h => (mem_filter.mp h).2,?_⟩
    rintro ⟨u,rfl,h⟩
    exact mem_filter.mpr ⟨prime u,u,rfl,h⟩
  obtain ⟨k,hk,s⟩ := assignLabels hn f sub (ok f sub inc)
  have div (u : ↥J) (l) : e u ∣ k l ↔ R u.val l := by
    have iff : e u ∈ support n (k l) ↔ e u ∣ k l := by simp [support,prime]
    rw [← iff,s,inc]
    exact ⟨fun ⟨v,a,h⟩ => e.injective a ▸ h,fun h => ⟨u,rfl,h⟩⟩
  refine ⟨k,hk,fun x => ?_⟩
  rw [← cnt]
  symm
  apply card_bij (fun u hu => e ⟨u,(mem_filter.mp hu).1⟩)
  · intro u hu
    exact mem_filter.mpr ⟨prime _,fun i => (div _ _).mpr ((mem_filter.mp hu).2 i)⟩
  · intro u hu v hv eq
    exact congrArg Subtype.val (e.injective eq)
  intro p hp
  obtain ⟨pp,a⟩ := mem_filter.mp hp
  let i : Fin b := ⟨0,hb⟩
  have m : p ∈ f (i,x i) := by rw [← s]; exact mem_filter.mpr ⟨pp,a i⟩
  obtain ⟨u,rfl,_⟩ := (inc _ _).mp m
  exact ⟨u.val,mem_filter.mpr ⟨u.property,fun j => (div _ _).mp (a j)⟩,rfl⟩

theorem slack (hb : 0 < b) (hn : 0 < n) (g : Word b → ℕ)
    (R : I → Label b → Prop) (J : Finset I) (cnt : ∀ x, (rows R J x).card = g x)
    (lt : J.card < n.primeFactors.card) (large : b < n.primeFactors.card) : Programs n g := by
  obtain ⟨q,hq,big⟩ := spare_prime large
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := ↥J) (s := n.primeFactors.erase q) (by rw [Fintype.card_coe,card_erase_of_mem hq];omega)
  have good (u) : e u ≠ q ∧ e u ∈ n.primeFactors := mem_erase.mp (he ⟨u,rfl⟩)
  refine compile hb hn g R J cnt e (fun u => (good u).2) ?_
  intro f _ inc l
  have miss : q ∉ f l := fun h => by
    obtain ⟨u,a,_⟩ := (inc _ _).mp h
    exact (good u).1 a
  apply le_trans (card_le_univ _)
  rw [show Fintype.card (Label b) = b*2 by simp [Label]]
  have z := Nat.mul_le_mul_right (q-1) (show 1 ≤ blocks n from blocks_pos hn)
  rw [one_mul] at z
  exact (show b*2 ≤ q-1 by omega).trans (z.trans (cap_miss hn hq miss))

theorem separated [Fintype I] (hb : 0 < b) (hn : 0 < n) (g : Word b → ℕ)
    (R : I → Label b → Prop) (cnt : ∀ x, (rows R univ x).card = g x)
    (size : Fintype.card I ≤ n.primeFactors.card) (sep : Separated R) : Programs n g := by
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := ↥(univ : Finset I)) (s := n.primeFactors) (by simpa using size)
  refine compile hb hn g R univ cnt e (fun u => he ⟨u,rfl⟩) ?_
  intro f _ inc l
  have mem (i : I) (m) : e ⟨i,mem_univ _⟩ ∈ f m ↔ R i m := by
    rw [inc]
    exact ⟨fun ⟨v,a,h⟩ => by rw [e.injective a] at h; exact h,fun h => ⟨_,rfl,h⟩⟩
  have inj : Function.Injective f := by
    intro x y eq
    exact sep.2 x y (fun u => by rw [← mem,← mem,eq])
  obtain ⟨i,hi⟩ := sep.1 l
  exact (card_le_one.mpr fun a ha b hb => inj ((mem_filter.mp ha).2.trans
    (mem_filter.mp hb).2.symm)).trans (cap_one hn (he ⟨⟨i,mem_univ _⟩,rfl⟩) (mt (mem i l).mp hi))

assert_kernel_only assignLabels
assert_kernel_only cap_miss
assert_kernel_only spare_prime
assert_kernel_only compile
assert_kernel_only slack
assert_kernel_only separated

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
