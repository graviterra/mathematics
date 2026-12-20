import TetraStereo.Combinatorics.FairBridgeCounts

/-! # An exact intermediate fair question

After doubling the space, both off-diagonal cells can be halved.
The two new joint tables are copies of a prescribed sparse table.
-/
namespace Graviterra.FairBridge
open Fintype
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] (f g u v : X → Bool)

private lemma allocate (q : Bool → Bool → ℕ)
    (hq : ∀ a b, q a b ≤ (cell f g a b).card) :
    ∃ c : X → Bool, ∀ a b, ((cell f g a b).filter fun x => c x = true).card = q a b := by
  choose T sub eq using fun a b => Finset.exists_subset_card_eq (hq a b)
  let c := fun x => decide (x ∈ T (f x) (g x))
  refine ⟨c,fun a b => ?_⟩
  have e : ((cell f g a b).filter fun x => c x = true) = T a b := by
    ext x
    simp only [Finset.mem_filter,c,decide_eq_true_eq]
    constructor
    · rintro ⟨h,k⟩
      obtain ⟨ea,eb⟩ := (Finset.mem_filter.mp h).2
      rwa [ea,eb] at k
    intro k
    have h := sub a b k
    obtain ⟨ea,eb⟩ := (Finset.mem_filter.mp h).2
    exact ⟨h,by rwa [ea,eb]⟩
  rw [e,eq]

private lemma pieces (c : X → Bool) (a : Bool) :
    (cell f c a true).card = ((cell f g a true).filter fun x => c x = true).card +
      ((cell f g a false).filter fun x => c x = true).card := by
  simpa [cell,Finset.filter_filter,and_assoc,and_left_comm,and_comm] using
    ((cell f c a true).card_filter_add_card_filter_not (fun x => g x = true)).symm

private lemma from_side (c : X → Bool) (z : ℕ)
    (hf : Fair f) (h : (cell f c false true).card = z)
    (k : (cell f c true true).card + z = size f true) :
    Fair c ∧ mismatch f c = 2*z := by
  have := col f c true
  have := row f c true
  have := total f
  have := total c
  unfold Fair at *
  rw [offdiag]
  omega

theorem third (hf : Fair f) (hg : Fair g) (hu : Fair u) (hv : Fair v)
    (small : 2 * mismatch u v ≤ card X) (le : mismatch f g ≤ 2 * mismatch u v)
    (even : 4 ∣ mismatch f g) :
    ∃ c : X → Bool, Fair c ∧ mismatch f c = mismatch u v ∧ mismatch g c = mismatch u v := by
  obtain ⟨r,er⟩ := even
  let z := (cell u v true false).card
  have ez : 2*z = mismatch u v := (fair_counts _ _ hu hv).1
  have a := fair_counts f g hf hg
  have h := total f
  have j := total g
  have ef : size f true = size f false := hf
  have eg : size g true = size g false := hg
  let q := fun x y : Bool => if x = y then
      (if x then size f true - z - r else z - r) else r
  have fits (x y : Bool) : q x y ≤ (cell f g x y).card := by
    cases x <;> cases y <;> simp [q] <;> omega
  obtain ⟨c,hc⟩ := allocate f g q fits
  have p (x : Bool) : (cell f c x true).card = q x true + q x false := by
    rw [pieces f g,hc,hc]
  have t (x : Bool) : (cell g c x true).card = q true x + q false x := by
    have k (b : Bool) : cell g f x b = cell f g b x := by simp [cell,and_comm]
    rw [pieces g f,k,k,hc,hc]
  have e := from_side f c z hf (by rw [p];simp [q];omega) (by rw [p];simp [q];omega)
  have d := from_side g c z hg (by rw [t];simp [q];omega) (by rw [t];simp [q];omega)
  exact ⟨c,e.1,e.2.trans ez,d.2.trans ez⟩

#print axioms third
end
end Graviterra.FairBridge
