import TetraStereo.Combinatorics.RadixWidth
import TetraStereo.Combinatorics.RadixCore
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Exact relabeling on binary cubes of asymptotically equal size

The group of all alphabet permutations acts on the entire cube at every
stage. A single invariant domain of density tending to one identifies it
with the diagonal action on words. Outside the image the action is trivial.
-/
namespace Graviterra.Radix.Clock
open Filter Topology Fintype Equiv
open scoped Classical
noncomputable section
variable (c : Clock) (A : Type) [Fintype A]

abbrev Words (k : ℕ) := Fin (c.n k) → A
abbrev Bits (k : ℕ) := Fin (c.width k (card A)) → Bool

def names (k : ℕ) : Perm A →* Perm (c.Words A k) where
  toFun g := Equiv.arrowCongr (Equiv.refl _) g
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

def code (k : ℕ) : Core (c.names A k) (c.Bits A k) :=
  (core_exists (c.names A k) (c.Bits A k)).choose

abbrev saved (k : ℕ) := (c.code A k).words

theorem equivariant (k : ℕ) (g : Perm A) (w : ↥(c.saved A k)) :
    (c.code A k).act g ((c.code A k).put w) =
      (c.code A k).put ⟨g ∘ w.val,(c.code A k).stable g _ w.property⟩ :=
  (c.code A k).on_word g w

theorem count (k : ℕ) :
    card (c.Words A k) - (c.saved A k).card ≤
    card (Perm A) * (card (c.Words A k) - card (c.Bits A k)) :=
  (core_exists (c.names A k) (c.Bits A k)).choose_spec

variable [Nonempty A]

theorem ratio_types :
    Tendsto (fun k => (card (c.Bits A k) : ℝ) / card (c.Words A k)) atTop (𝓝 1) := by
  simpa only [Bits,Words,card_fun,card_fin,card_bool,Nat.cast_pow,Nat.cast_ofNat] using
    c.ratio (card A) Fintype.card_pos

private theorem lower (k : ℕ) :
    1 - (card (Perm A) : ℝ) * |(card (c.Bits A k) : ℝ) / card (c.Words A k) - 1| ≤
      ((c.saved A k).card : ℝ) / card (c.Words A k) := by
  let W := card (c.Words A k)
  let B := card (c.Bits A k)
  let G := card (Perm A)
  let T := (c.saved A k).card
  have h : W - T ≤ G * (W - B) := c.count A k
  have hw : 0 < (W:ℝ) := by exact_mod_cast (Fintype.card_pos (α := c.Words A k))
  have hs : T ≤ W := Finset.card_le_univ _
  have hg : 0 ≤ (G:ℝ) := by positivity
  change 1 - (G:ℝ) * |(B:ℝ)/W - 1| ≤ (T:ℝ)/W
  by_cases e : B ≤ W
  · have m := (show ((W - T : ℕ) : ℝ) ≤ ((G * (W - B) : ℕ) : ℝ) by exact_mod_cast h)
    rw [Nat.cast_sub hs,Nat.cast_mul,Nat.cast_sub e] at m
    rw [abs_of_nonpos (sub_nonpos.mpr (by rw [div_le_iff₀ hw,one_mul];exact_mod_cast e))]
    field_simp
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge e),mul_zero] at h
    rw [show T = W by omega,div_self hw.ne']
    exact sub_le_self _ (mul_nonneg hg (abs_nonneg _))

theorem word_density :
    Tendsto (fun k => ((c.saved A k).card : ℝ) / card (c.Words A k)) atTop (𝓝 1) := by
  have t := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
  have l := t.sub (((c.ratio_types A).sub t).abs.const_mul (card (Perm A) : ℝ))
  simp only [sub_self,abs_zero,mul_zero,sub_zero] at l
  refine l.squeeze t (c.lower A) fun k => ?_
  have hw : 0 < (card (c.Words A k) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hw,one_mul]
  exact_mod_cast (Finset.card_le_univ (c.saved A k))

theorem cube_density :
    Tendsto (fun k => ((c.saved A k).card : ℝ) / card (c.Bits A k)) atTop (𝓝 1) := by
  have t := (c.word_density A).div (c.ratio_types A) one_ne_zero
  rw [div_one] at t
  apply t.congr'
  refine Eventually.of_forall fun k => ?_
  have hw : (card (c.Words A k) : ℝ) ≠ 0 := by exact_mod_cast
    (Fintype.card_pos (α := c.Words A k)).ne'
  exact div_div_div_cancel_right₀ hw _ _

#print axioms equivariant
#print axioms count
#print axioms word_density
#print axioms cube_density
end
end Graviterra.Radix.Clock
