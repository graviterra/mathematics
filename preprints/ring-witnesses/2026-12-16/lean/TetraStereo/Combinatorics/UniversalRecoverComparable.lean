import TetraStereo.Combinatorics.UniversalRecoverPrimitive

/-!
# A single flipped residue forces a prescribed multiple of the base period

Every nonconstant word of period p has a nearest primitive q-word, for
every proper multiple q. All q choices of the exceptional residue work.
-/
namespace TetraStereo.Combinatorics.Universal.Recover
open Finset

variable {p q n : ℕ} {x y : ℕ → Bool}

def flipResidue (q a : ℕ) (x : ℕ → Bool) (i : ℕ) :=
  if i % q = a % q then !(x i) else x i

theorem flip_diff (q a i : ℕ) (x : ℕ → Bool) :
    x i ≠ flipResidue q a x i ↔ i % q = a % q := by
  by_cases h : i % q = a % q <;> cases e : x i <;> simp [flipResidue,h,e]

private theorem word_of_pair (h : 0 < q) (per : ∀ i, y i = y (i%q))
    {a b : ℕ} (ne : y a ≠ y b) : Word q y := by
  have both (z : Bool) : ∃ i ∈ range q, y i = z := by
    have e : y a = z ∨ y b = z := by
      clear per
      cases z <;> cases g : y a <;> cases f : y b <;> simp_all
    rcases e with l|r
    · exact ⟨a%q,mem_range.mpr (Nat.mod_lt _ h),(per a).symm.trans l⟩
    exact ⟨b%q,mem_range.mpr (Nat.mod_lt _ h),(per b).symm.trans r⟩
  obtain ⟨i,hi,e⟩ := both true
  obtain ⟨j,hj,f⟩ := both false
  refine ⟨per,card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩⟩,?_⟩
  have sub : (range q).filter (fun i => y i = true) ⊂ range q :=
    ⟨filter_subset _ _,fun h => by simpa [f] using (mem_filter.mp (h hj)).2⟩
  simpa [weight] using card_lt_card sub

private theorem different {a t : ℕ} (h : ¬ q ∣ t) :
    (a+t)%q ≠ a%q := by
  intro e
  apply h
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' a e)

/-- A period t of the modified word either preserves the exceptional residue,
or forces the base word to disagree at a and a+t. The latter is impossible
because their translates by p avoid the exception and agree. -/
theorem flip_primitive (hx : Word p x) (pq : p ∣ q) (lt : p < q) (a : ℕ) :
    Primitive q (flipResidue q a x) := by
  have hp := hx.large
  have notp : ¬ q ∣ p := fun h => lt.not_ge (Nat.le_of_dvd (by omega) h)
  have normal (t : ℕ) (h : ¬ q ∣ t) : flipResidue q a x (a+t) = x (a+t) :=
    if_neg (different h)
  have old : flipResidue q a x (a+p) = x a :=
    (normal p notp).trans (hx.shift dvd_rfl a)
  have changed : x a ≠ flipResidue q a x a := (flip_diff q a a x).mpr rfl
  constructor
  · refine word_of_pair (by omega) ?_ (a := a+p) (b := a) (old.symm ▸ changed)
    intro i
    have eq : x (i%q) = x i := by rw [hx.1 (i%q),Nat.mod_mod_of_dvd i pq,← hx.1]
    simp only [flipResidue,Nat.mod_mod,eq]
  intro t per
  by_contra h
  have diff := (normal t h).symm.trans (per a)
  have pt : ¬ p ∣ t := fun d => changed ((hx.shift d a).symm.trans diff)
  have avoid : ¬ q ∣ p+t := fun d => pt ((Nat.dvd_add_right dvd_rfl).mp (pq.trans d))
  have e := per (a+p)
  rw [old, Nat.add_assoc,normal (p+t) avoid,Nat.add_comm p t,← Nat.add_assoc,
    hx.shift dvd_rfl] at e
  exact changed (e.symm.trans diff)

theorem flip_gap (hx : Word p x) (pq : p ∣ q) (lt : p < q) (qn : q ∣ n) (a : ℕ) :
    mismatch n x (flipResidue q a x) = n/q := by
  have block : mismatch q x (flipResidue q a x) = 1 := by
    have eq : (range q).filter (fun i => x i ≠ flipResidue q a x i) = {a%q} := by
      ext i
      rw [mem_filter,mem_range,flip_diff,mem_singleton]
      constructor
      · rintro ⟨l,g⟩
        rwa [Nat.mod_eq_of_lt l] at g
      rintro rfl
      exact ⟨Nat.mod_lt _ (by omega),Nat.mod_mod _ _⟩
    rw [mismatch,eq,card_singleton]
  have e := mismatch_repeat hx (flip_primitive hx pq lt a).1 pq dvd_rfl (n/q)
  rwa [Nat.div_mul_cancel qn,block,mul_one] at e

theorem comparable_lower (hx : Word p x) (hy : Primitive q y)
    (pq : p ∣ q) (lt : p < q) (qn : q ∣ n) : n/q ≤ mismatch n x y := by
  have ne : x ≠ y := by
    rintro rfl
    exact lt.not_ge (Nat.le_of_dvd (by have := hx.large; omega) (hy.2 p (hx.shift dvd_rfl)))
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  have m : 0 < mismatch q x y := by
    rw [mismatch,card_pos]
    refine ⟨i%q,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩⟩
    rwa [← hy.1.1,hx.1 (i%q),Nat.mod_mod_of_dvd i pq,← hx.1]
  have e := mismatch_repeat hx hy.1 pq dvd_rfl (n/q)
  rw [Nat.div_mul_cancel qn] at e
  rw [e]
  exact Nat.le_mul_of_pos_right _ m

theorem comparable_at (hx : Word p x) (pq : p ∣ q) (lt : p < q) (qn : q ∣ n) :
    IsLeast {d : ℕ | ∃ y, Primitive q y ∧ mismatch n x y = d} (n/q) := by
  refine ⟨⟨_,flip_primitive hx pq lt 0,flip_gap hx pq lt qn 0⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact comparable_lower hx hy pq lt qn

theorem comparable_minimum (hp : 2 ≤ p) (pq : p ∣ q) (lt : p < q) (qn : q ∣ n) :
    IsLeast {d : ℕ | ∃ x y, Primitive p x ∧ Primitive q y ∧ mismatch n x y = d} (n/q) := by
  obtain ⟨y,b,c⟩ := (comparable_at (word_pulse hp) pq lt qn).1
  refine ⟨⟨_,y,primitive_pulse hp,b,c⟩,?_⟩
  rintro _ ⟨x,y,hx,hy,rfl⟩
  exact comparable_lower hx.1 hy pq lt qn

assert_kernel_only flip_diff
assert_kernel_only flip_primitive
assert_kernel_only flip_gap
assert_kernel_only comparable_lower
assert_kernel_only comparable_at
assert_kernel_only comparable_minimum
end TetraStereo.Combinatorics.Universal.Recover
