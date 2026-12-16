import TetraStereo.Combinatorics.UniversalRecoverDefectBridge
import TetraStereo.Combinatorics.UniversalRecoverPrimitive

/-! # All mixed cyclic words and their exact spatial periods

The least period is recovered from the complete shift stabilizer, including
composite periods and the identity-only case p = n. Realizations are regular
placements in the unit-pendant domain with the prescribed registered heights.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Defect

open Function Finset UniversalStereo HexagonStrip HexagonCage
open Choice Choice.Orbit Choice.Orbit.Exchange Choice.Orbit.Exchange.Bands
open Choice.Orbit.Exchange.Bands.UnitRing

variable {n p k : ℕ} {x : ℕ → Bool} {w : ZMod n → Bool}

def unfoldRing (w : ZMod n → Bool) (i : ℕ) := w i

theorem unfold_period [NeZero n] :
    Periodic (unfoldRing w) k ↔ Periodic w (k : ZMod n) := by
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective i
    simpa only [unfoldRing,Nat.cast_add] using h j
  intro h i
  simpa only [unfoldRing,Nat.cast_add] using h (i : ZMod n)

theorem unfold_register (hd : p ∣ n) (h : Word p x) :
    unfoldRing (register n x) = x := by
  funext i
  rw [unfoldRing,register,ZMod.val_natCast,h.1 (i % n),Nat.mod_mod_of_dvd _ hd,← h.1 i]

theorem primitive_period [NeZero n] (hd : p ∣ n) (h : Primitive p x) :
    Periodic (register n x) (k : ZMod n) ↔ p ∣ k := by
  rw [← unfold_period,unfold_register hd h.1]
  exact ⟨h.2 k,fun c => h.1.shift c⟩

variable [NeZero n]

theorem register_unfold (w : ZMod n → Bool) : register n (unfoldRing w) = w := by
  funext i
  rw [register,unfoldRing,ZMod.natCast_zmod_val]

theorem primitive_realization (hn : 3 ≤ n) (hd : p ∣ n) (h : Primitive p x) :
    shape (register n x) 1 ∈ admissible n ∧
      ∀ k : ℕ, Moves (marking n) (admissible n) (shape (register n x) 1) (step n ^ k) ↔ p ∣ k := by
  have m := (on_ring hd h.1).2
  exact ⟨valid hn m _,fun k => (moves_iff hn m k).trans (primitive_period hd h)⟩

/-- Each positive cyclic period supplies a full nonconstant block. -/
theorem block_of_period (mix : Mixed w) (hp : 0 < p) (per : Periodic w (p : ZMod n)) :
    Word p (unfoldRing w) := by
  have h := unfold_period.mpr per
  have red (i : ℕ) : unfoldRing w i = unfoldRing w (i % p) := by
    simpa only [Nat.cast_id,Nat.mod_add_div'] using h.nat_mul (i / p) (i % p)
  have both (v : Bool) : ∃ i ∈ range p, unfoldRing w i = v := by
    obtain ⟨i,hi⟩ : ∃ i, w i = v := by
      by_contra! bad
      obtain ⟨a,b,ne⟩ := mix
      have u := bad a
      have z := bad b
      cases v <;> cases e : w a <;> cases f : w b <;> simp_all
    exact ⟨i.val % p,mem_range.mpr (Nat.mod_lt _ hp),by
      rw [← red,unfoldRing,ZMod.natCast_zmod_val,hi]⟩
  obtain ⟨i,hi,e⟩ := both true
  obtain ⟨j,hj,f⟩ := both false
  refine ⟨red,card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩⟩,?_⟩
  have sub : (range p).filter (fun i => unfoldRing w i = true) ⊂ range p :=
    ⟨filter_subset _ _,fun u => by simpa [f] using (mem_filter.mp (u hj)).2⟩
  simpa [weight] using card_lt_card sub

/-- The positive generator divides n because the full turn is a period. -/
theorem least_period (mix : Mixed w) :
    ∃! p : ℕ, 2 ≤ p ∧ p ∣ n ∧ Primitive p (unfoldRing w) := by
  classical
  have full : Periodic w (n : ZMod n) := by intro i; simp
  have somePer : ∃ t : ℕ, 0 < t ∧ Periodic w (t : ZMod n) := ⟨n,NeZero.pos n,full⟩
  let d := Nat.find somePer
  have a : 0 < d ∧ Periodic w (d : ZMod n) := Nat.find_spec somePer
  have divides (t : ℕ) (h : Periodic w (t : ZMod n)) : d ∣ t := by
    have lo : d ≤ d.gcd t :=
      Nat.find_min' somePer ⟨Nat.gcd_pos_of_pos_left t a.1,common_period a.2 h⟩
    have eq : d = d.gcd t := le_antisymm lo (Nat.le_of_dvd a.1 (Nat.gcd_dvd_left d t))
    exact eq.symm ▸ Nat.gcd_dvd_right d t
  have pr : Primitive d (unfoldRing w) :=
    ⟨block_of_period mix a.1 a.2,fun t h => divides t (unfold_period.mp h)⟩
  exact ⟨d,⟨pr.1.large,divides n full,pr⟩,fun _ h => h.2.2.unique pr⟩

theorem mixed_realization (hn : 3 ≤ n) (mix : Mixed w) :
    ∃! p : ℕ, 2 ≤ p ∧ p ∣ n ∧ Primitive p (unfoldRing w) ∧
      shape w 1 ∈ admissible n ∧
      ∀ k : ℕ, Moves (marking n) (admissible n) (shape w 1) (step n ^ k) ↔ p ∣ k := by
  obtain ⟨p,⟨lb,hd,h⟩,_⟩ := least_period mix
  have r := primitive_realization hn hd h
  rw [register_unfold] at r
  exact ⟨p,⟨lb,hd,h,r⟩,fun _ e => e.2.2.1.unique h⟩

assert_kernel_only unfold_period
assert_kernel_only unfold_register
assert_kernel_only register_unfold
assert_kernel_only primitive_period
assert_kernel_only primitive_realization
assert_kernel_only block_of_period
assert_kernel_only least_period
assert_kernel_only mixed_realization
end TetraStereo.Combinatorics.Universal.Recover.Defect
