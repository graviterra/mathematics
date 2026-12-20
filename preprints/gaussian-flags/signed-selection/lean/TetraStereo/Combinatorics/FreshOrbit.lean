import TetraStereo.Combinatorics.SignedOrbit
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range

/-!
# Moving a finite block of signed readings to fresh coordinates

Exchange two adjacent equally long blocks, leaving every spectator bit alone.
Conjugation transports all local presentations, including both signed orbits.
-/
namespace Graviterra.SignedOrbit
noncomputable section

def exchangeIndex (n i : ℕ) : ℕ :=
  if i < n then i+n else if i < 2*n then i-n else i

@[simp] theorem exchangeIndex_twice (n i : ℕ) :
    exchangeIndex n (exchangeIndex n i) = i := by
  unfold exchangeIndex
  split_ifs <;> omega

def exchangeBits (n : ℕ) (x : World) (i : ℕ) := x (exchangeIndex n i)

theorem exchangeBits_twice (n : ℕ) (x : World) : exchangeBits n (exchangeBits n x) = x := by
  funext i
  simp [exchangeBits]

theorem exchangeBits_local (n : ℕ) : LocalMap (Finset.range (2*n)) (exchangeBits n) := by
  constructor
  · intro x i hi
    simp only [Finset.mem_range] at hi
    have h : exchangeIndex n i = i := by unfold exchangeIndex; split_ifs <;> omega
    simp [exchangeBits, h]
  · intro x y e i hi
    apply e (exchangeIndex n i)
    simp only [Finset.mem_range] at *
    unfold exchangeIndex
    split_ifs <;> omega

def exchange (n : ℕ) : Perm :=
  ⟨⟨exchangeBits n, exchangeBits n, exchangeBits_twice n, exchangeBits_twice n⟩,
    Finset.range (2*n), exchangeBits_local n, exchangeBits_local n⟩

@[simp] theorem exchange_square (n : ℕ) : exchange n * exchange n = 1 :=
  Subtype.ext (Equiv.ext (exchangeBits_twice n))

variable {s : Finset ℕ} {n i : ℕ}

theorem exchange_mem : i ∈ s.image (exchangeIndex n) ↔ exchangeIndex n i ∈ s := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    simpa using hj
  · exact fun h => Finset.mem_image.mpr ⟨_, h, exchangeIndex_twice _ _⟩

theorem exchange_mem' : exchangeIndex n i ∈ s.image (exchangeIndex n) ↔ i ∈ s := by
  rw [exchange_mem, exchangeIndex_twice]

theorem exchange_agree (s : Finset ℕ) (n : ℕ) (x y : World) :
    (∀ i ∈ s, x i = y i) ↔
      (∀ i ∈ s.image (exchangeIndex n), (exchange n).val x i = (exchange n).val y i) := by
  constructor
  · exact fun h i hi => h _ (exchange_mem.mp hi)
  · intro h i hi
    have e : x (exchangeIndex n (exchangeIndex n i)) = y (exchangeIndex n (exchangeIndex n i)) :=
      h _ (exchange_mem'.mpr hi)
    simpa using e

theorem exchange_agree_outside (s : Finset ℕ) (n : ℕ) (x y : World) :
    (∀ i ∉ s, x i = y i) ↔
      (∀ i ∉ s.image (exchangeIndex n), (exchange n).val x i = (exchange n).val y i) := by
  constructor
  · exact fun h i hi => h _ (mt exchange_mem.mpr hi)
  · intro h i hi
    have e : x (exchangeIndex n (exchangeIndex n i)) = y (exchangeIndex n (exchangeIndex n i)) :=
      h _ (mt exchange_mem'.mp hi)
    simpa using e

theorem exchange_mark (n i : ℕ) (b : Bool) (q : ℚ) :
    rename (exchange n) (mark i b q) = mark (exchangeIndex n i) b q := by
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  cases b
  · change (∀ j, j ≠ i → x (exchangeIndex n j) = y (exchangeIndex n j)) ↔
      (∀ j, j ≠ exchangeIndex n i → x j = y j)
    constructor
    · intro h j hj
      have h' : exchangeIndex n j ≠ i := by
        intro e
        apply hj
        rw [← e, exchangeIndex_twice]
      simpa using h _ h'
    · intro h j hj
      apply h
      intro e
      apply hj
      simpa using congrArg (exchangeIndex n) e
  · rfl

theorem exchange_local {f : World → World} (n : ℕ) (h : LocalMap s f) :
    LocalMap (s.image (exchangeIndex n)) (exchangeBits n ∘ f ∘ exchangeBits n) := by
  constructor
  · intro x i hi
    change f (exchangeBits n x) (exchangeIndex n i) = x i
    rw [h.outside _ _ (mt exchange_mem.mpr hi)]
    simp [exchangeBits]
  · intro x y e i hi
    exact h.inside _ _ (fun j hj => e _ (exchange_mem'.mpr hj)) _ (exchange_mem.mp hi)

theorem exchange_conj (n : ℕ) {k : Perm} (hk : Within s k.val) :
    Within (s.image (exchangeIndex n)) (exchange n * k * exchange n).val :=
  ⟨exchange_local n hk.1, exchange_local n hk.2⟩

theorem exchange_supported (n : ℕ) (l : Label) (h : Supported s l) :
    Supported (s.image (exchangeIndex n)) (rename (exchange n) l) := by
  obtain ⟨i,hi,k,hk,e⟩ := h
  refine ⟨exchangeIndex n i, exchange_mem'.mpr hi, exchange n * k * exchange n,
    exchange_conj n hk, ?_⟩
  rw [rename_sign, rename_threshold, ← exchange_mark, ← Equiv.Perm.mul_apply,
    ← rename_mul, mul_assoc (exchange n * k), exchange_square, mul_one, rename_mul,
    Equiv.Perm.mul_apply]
  exact congrArg (rename (exchange n)) e

/-- The same permutation moves both spectator conventions and every supported label. -/
theorem fresh (s : Finset ℕ) :
    ∃ (t : Finset ℕ) (g : Perm), Disjoint s t ∧
      (∀ x y : World, (∀ i ∈ s, x i = y i) ↔ (∀ i ∈ t, g.val x i = g.val y i)) ∧
      (∀ x y : World, (∀ i ∉ s, x i = y i) ↔ (∀ i ∉ t, g.val x i = g.val y i)) ∧
      ∀ l, Supported s l → Supported t (rename g l) := by
  let n := s.sup id + 1
  have small : ∀ i ∈ s, i < n := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  refine ⟨s.image (exchangeIndex n), exchange n, ?_, exchange_agree s n,
    exchange_agree_outside s n, exchange_supported n⟩
  apply Finset.disjoint_left.mpr
  intro i hi h
  have a := small i hi
  have b := small _ (exchange_mem.mp h)
  rw [exchangeIndex, if_pos a] at b
  omega

#print axioms exchange_mark
#print axioms exchange_supported
#print axioms fresh


end
end Graviterra.SignedOrbit
