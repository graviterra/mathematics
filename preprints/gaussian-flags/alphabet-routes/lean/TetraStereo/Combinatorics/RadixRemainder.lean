import TetraStereo.Combinatorics.RadixRoutes

/-! # A boundary forced by indivisibility

The first letter of a saved word has equal fibers under every alphabet
renaming. Consequently the saved set is a multiple of the alphabet size.
An odd prime factor forces an unused string at every stage, however large.
-/
namespace Graviterra.Radix.Clock
open Equiv Fintype
open scoped Classical
noncomputable section
variable (c : Clock) (A : Type) [Fintype A] (k : ℕ)

def first : Fin (c.n k) := ⟨0,lt_of_le_of_lt (Nat.zero_le _) (c.grow k)⟩

abbrev fiber (a : A) := {w : ↥(c.saved A k) // w.val (c.first k) = a}

def splitHead (a : A) : ↥(c.saved A k) ≃ A × c.fiber A k a where
  toFun w :=
    let b := w.val (c.first k)
    (b,⟨(c.code A k).shift (Equiv.swap b a) w, by
      change Equiv.swap b a b = a
      exact Equiv.swap_apply_left _ _⟩)
  invFun z := (c.code A k).shift (Equiv.swap z.1 a) z.2.val
  left_inv w := by
    apply Subtype.ext
    funext j
    exact Equiv.swap_apply_self _ _ _
  right_inv := by
    rintro ⟨b,w,hw⟩
    have e : ((c.code A k).shift (Equiv.swap b a) w).val (c.first k) = b := by
      change Equiv.swap b a (w.val (c.first k)) = b
      rw [hw,Equiv.swap_apply_right]
    apply Prod.ext
    · exact e
    · apply Subtype.ext
      apply Subtype.ext
      funext j
      change Equiv.swap (((c.code A k).shift (Equiv.swap b a) w).val (c.first k)) a
        (Equiv.swap b a (w.val j)) = w.val j
      rw [e,Equiv.swap_apply_self]

theorem divides [Nonempty A] : card A ∣ (c.saved A k).card := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have h := Fintype.card_congr (c.splitHead A k a)
  rw [Fintype.card_coe,card_prod] at h
  exact ⟨_,h⟩

theorem unused [Nonempty A] {p : ℕ} (hp : p.Prime) (h : p ∣ card A) (ne : p ≠ 2) :
    ∃ x : c.Bits A k, x ∉ Set.range (c.code A k).put := by
  by_contra! hh
  have surj : Function.Surjective (c.code A k).put := fun x => hh x
  have eq := card_congr (Equiv.ofBijective _ ⟨(c.code A k).put.injective,surj⟩)
  rw [card_coe,c.bits_card] at eq
  have d : p ∣ 2 ^ c.width k (card A) := eq ▸ (dvd_trans h (c.divides A k))
  exact ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d))

theorem global_fixed [Nonempty A] {p : ℕ} (hp : p.Prime) (h : p ∣ card A) (ne : p ≠ 2)
    (v : View c A) : ∃ y, ∀ g : Perm A, v.route v k g y = y := by
  obtain ⟨x,hx⟩ := c.unused A k hp h ne
  refine ⟨(v.link k).symm x, fun g => ?_⟩
  rw [View.route,trans_apply,trans_apply,apply_symm_apply,(c.code A k).outside g x hx]

#print axioms divides
#print axioms unused
#print axioms global_fixed
end
end Graviterra.Radix.Clock
