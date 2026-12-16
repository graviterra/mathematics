import TetraStereo.Combinatorics.LeapBoolTwo

/-! # The three-positive square forces a nonzero multiple of the radical -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

def cornerBound (n : ℕ) : Prop :=
  2 < n.primeFactors.card ∨ n.primeFactors.card = 2 ∧ 2 ≤ blocks n

def pair (a c : Bool) : Word 2 := fun i => if i = 0 then a else c

@[simp] theorem pair_zero (a c : Bool) : pair a c 0 = a := rfl
@[simp] theorem pair_one (a c : Bool) : pair a c 1 = c := rfl

theorem pair_ext (x : Word 2) : pair (x 0) (x 1) = x := by
  funext i
  rcases coord i with rfl|rfl <;> rfl

theorem corner_lower (h : Robust 2 1 n) : cornerBound n := by
  have bound : 2 ≤ n.primeFactors.card := by simpa using lower (by decide) h
  rcases bound.eq_or_lt with e|lt
  · refine Or.inr ⟨e.symm,?_⟩
    by_contra! small
    let A (x : Word 2) := x 0 = false ∨ x 1 = false
    obtain ⟨k,ok,a⟩ := h.2 A
    have hn : 0 < n := lt_of_lt_of_le (by decide) h.1
    have uniq (l : Label 2) {p q} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
        (u : p ∣ k l) (v : q ∣ k l) : p = q := by
      by_contra ne
      have sub : ({p,q} : Finset ℕ) ⊆ support n (k l) := by
        simp only [insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_filter.mpr ⟨hp,u⟩,mem_filter.mpr ⟨hq,v⟩⟩
      have c := card_le_card sub
      rw [card_pair ne] at c
      have full : support n (k l) = n.primeFactors :=
        eq_of_subset_of_card_le (filter_subset _ _) (e.ge.trans c)
      have pos := card_pos.mpr (show (codesFor n n.primeFactors).Nonempty from
        ⟨k l,mem_codesFor.mpr ⟨(ok.2 l).1,(ok.2 l).2,full⟩⟩)
      rw [full_count hn] at pos
      omega
    have pick (x y : Bool) (a' : A (pair x y)) :
        ∃ p ∈ n.primeFactors, p ∣ k (0,x) ∧ p ∣ k (1,y) := by
      obtain ⟨p,hp⟩ := one_le_card.mp ((a _).1 a')
      obtain ⟨pr,both⟩ := mem_filter.mp hp
      exact ⟨p,pr,both 0,both 1⟩
    obtain ⟨p,hp,u,v⟩ := pick false false (Or.inl rfl)
    obtain ⟨q,hq,q0,q1⟩ := pick false true (Or.inl rfl)
    obtain ⟨r,hr,r1,r0⟩ := pick true false (Or.inr rfl)
    have eq := uniq (0,false) hp hq u q0
    have er := uniq (1,false) hp hr v r0
    subst q
    subst r
    have hit : p ∈ hits n k (pair true true) := by
      refine mem_filter.mpr ⟨hp,fun i => ?_⟩
      rcases coord i with rfl|rfl
      · exact r1
      exact q1
    rw [(a _).2 (by simp [A])] at hit
    exact notMem_empty _ hit
  exact Or.inl lt

abbrev Mask := Bool × Bool
def budget (m : Mask) := if m.2 then if m.1 then 1 else 2 else 4

/-- Masks use the small prime first. The two exceptional constant-row
patterns avoid duplicating the full class or using the large prime three times. -/
def masks (a c e f : Bool) (l : Label 2) : Mask :=
  if a && c && e && f then (true,false) else
  if !a && !c && e && f then (l.1 != 0 || l.2,false) else
  if l.1 = 0 then (!l.2,l.2) else if l.2 then (c,f) else (a,e)

def overlap (s t : Mask) := (s.1 && t.1).toNat + (s.2 && t.2).toNat

set_option maxHeartbeats 2000000 in
theorem table : ∀ a c e f : Bool,
    (∀ l : Label 2, (univ.filter fun m => masks a c e f m = masks a c e f l).card ≤
        budget (masks a c e f l)) ∧
    (∀ u v : Bool, overlap (masks a c e f (0,u)) (masks a c e f (1,v)) =
      (if u then if v then f else e else if v then c else a).toNat) := by
  decide +kernel

def decode (p q : ℕ) (m : Mask) : Finset ℕ :=
  ({p,q} : Finset ℕ).filter fun r => if r = p then m.1 = true else m.2 = true

theorem decode_left (p q : ℕ) (m : Mask) : p ∈ decode p q m ↔ m.1 = true := by
  simp [decode]

theorem decode_right {p q : ℕ} (ne : p ≠ q) (m : Mask) :
    q ∈ decode p q m ↔ m.2 = true := by
  simp [decode,Ne.symm ne]

theorem decode_inj {p q : ℕ} (ne : p ≠ q) : Function.Injective (decode p q) := by
  intro u v eq
  apply Prod.ext
  · have a := (decode_left p q u).symm.trans (by rw [eq,decode_left])
    simpa using a
  have a := (decode_right ne u).symm.trans (by rw [eq,decode_right ne])
  simpa using a

theorem mask_budget (hn : 0 < n) (h : 2 ≤ blocks n) {p q : ℕ}
    (eq : n.primeFactors = {p,q}) (lt : p < q) (m : Mask) :
    budget m ≤ capacity n (decode p q m) := by
  have hp : p ∈ n.primeFactors := by simp [eq]
  have hq : q ∈ n.primeFactors := by simp [eq]
  have qp := (prime_of_mem_primeFactors hp).two_le
  by_cases c : m.2 = true
  · by_cases a : m.1 = true
    · have full : decode p q m = n.primeFactors := by simp [decode,eq,a,c]
      rw [full,full_capacity]
      simp [budget,a,c]
      omega
    have miss : p ∉ decode p q m := mt (decode_left p q m).mp a
    simpa [budget,c,a] using h.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < p-1)).trans
      (cap_miss hn hp miss))
  have miss : q ∉ decode p q m := mt (decode_right lt.ne m).mp c
  have l := (Nat.mul_le_mul h (by omega : 2 ≤ q-1)).trans (cap_miss hn hq miss)
  simpa [budget,c] using l

assert_kernel_only corner_lower
assert_kernel_only table
assert_kernel_only decode_inj
assert_kernel_only mask_budget

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
