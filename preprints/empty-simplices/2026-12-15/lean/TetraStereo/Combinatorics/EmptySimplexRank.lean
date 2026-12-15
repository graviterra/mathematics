import Mathlib.Data.Fintype.EquivFin
import TetraStereo.Combinatorics.EmptySimplexRankVariance

/-!
# The exact rank obstruction near the last possible dilation
The argument bounds the size of every finite additive message group whose nonzero
words have the required height. Coordinates need not have sum zero.
-/
namespace EmptySimplexRank
open Finset
universe u
variable {A ι : Type*} [AddCommGroup A] [Fintype A] {p a s : ℕ} [Fact p.Prime]

private theorem numeric (P Q N S : ℤ) (hp : 2 ≤ P) (hq : P^2 ≤ Q)
    (hn : 4+S ≤ N) (hs : 3*S^2 ≤ N) (hz : 1 ≤ S)
    (ineq : N*Q*(P-1)*(P-2) + 3*P*S*N*Q ≤ 3*(Q*P^2*S^2 + P^2*S*N)) : False := by
  let V := (N-3*S^2)*P^2 + N*((3*S-3)*P+2)
  have hN : 0 < N := by omega
  have v : 3*S*N < V := by
    unfold V
    by_cases hs' : S = 1
    · subst S
      have hp2 : 4 ≤ P^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hp2 (show 0 ≤ N-3 by omega)]
    · have hs' : 2 ≤ S := by omega
      have hcoef : 3*S < (3*S-3)*P+2 := by
        linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 3*S-3 by omega)]
      linarith [mul_lt_mul_of_pos_left hcoef hN,
        mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg P)]
  have hQ : 0 < Q := by nlinarith
  have hright := mul_lt_mul_of_pos_left v hQ
  have hleft := mul_le_mul_of_nonneg_right hq
    (show 0 ≤ 3*S*N by exact mul_nonneg (by omega) (by omega))
  unfold V at hright
  linarith

theorem independent_impossible {S : Finset ι} {f : ι → A →+ ZMod p}
    (ha : 2 ≤ a) (hn : S.card = 2*a+s) (hs : 3*s^2 ≤ S.card) (hz : 1 ≤ s)
    (H : High S f a) (hf : ∀ i ∈ S, Function.Surjective (f i))
    (hind : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Function.Surjective ((f i).prod (f j))) :
    False := by
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have hq : p^2 ≤ Fintype.card A := by
    simpa [Fintype.card_prod, ZMod.card, pow_two] using
      Fintype.card_le_of_surjective _ (hind i hi j hj ne)
  have hp := (Fact.out : p.Prime).two_le
  have low : 4 + s ≤ S.card := by omega
  apply numeric p (Fintype.card A) S.card s
  · omega
  · exact_mod_cast hq
  · exact_mod_cast low
  · exact_mod_cast hs
  · omega
  · linarith [net_energy S f hf hind, net_upper H hn hf]

omit [Fintype A] in
theorem erase_zero [DecidableEq ι] {S : Finset ι} {f : ι → A →+ ZMod p}
    (H : High S f a) {i : ι} (hi : i ∈ S) (hz : ∀ x, f i x = 0) :
    High (S.erase i) f a := by
  intro x hx
  have h := H x hx
  rw [← sum_erase_add _ _ hi, hz, ZMod.val_zero, add_zero] at h
  exact h

omit [Fintype A] in
theorem restrict {S : Finset ι} {f : ι → A →+ ZMod p}
    (H : High S f a) (K : AddSubgroup A) :
    High S (fun i ↦ (f i).comp K.subtype) a := by
  intro x hx
  exact H x (fun he ↦ hx (Subtype.ext he))

/-- The bound for an arbitrary active set of coordinates. Restricting to a kernel
costs a factor p and deletes two positions. -/
theorem active_bound (ha : 2 ≤ a) (s : ℕ) :
    ∀ {X : Type u} [AddCommGroup X] [Fintype X] (S : Finset ι) (f : ι → X →+ ZMod p),
      S.card = 2*a+s → 3*s^2 ≤ S.card → High S f a →
      Fintype.card X ≤ p^(s/2+1) := by
  classical
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro X _ _ S f hn hs H
    have hp := (Fact.out : p.Prime).two_le
    have step (d : ℕ) (hd : d ≤ s) (hd' : 0 < d) :
        3*(s-d)^2 ≤ S.card-d := by
      have he := Nat.sub_add_cancel hd
      have hpos : d ≤ d^2 := by nlinarith
      have h' : 3*(s-d)^2 + d ≤ 3*s^2 := by
        calc
          _ ≤ 3*((s-d)+d)^2 := by nlinarith [Nat.zero_le ((s-d)*d)]
          _ = _ := by rw [he]
      omega
    by_cases small : Fintype.card X ≤ p
    · exact small.trans (Nat.le_self_pow (by omega) _)
    have large : p < Fintype.card X := by omega
    obtain ⟨x,hx⟩ := Fintype.exists_ne_of_one_lt_card
      (show 1 < Fintype.card X by omega) 0
    have hf (i) (hi : i ∈ S) : Function.Surjective (f i) ∨
        Fintype.card X ≤ p^(s/2+1) := by
      by_cases hy : ∃ y, f i y ≠ 0
      · exact Or.inl (onto _ hy)
      right
      have h' := erase_zero H hi (fun y ↦ not_not.mp (fun h ↦ hy ⟨y,h⟩))
      have hcard := card_erase_of_mem hi
      have hle := length_ge h' hx
      have hd : 1 ≤ s := by omega
      have ht := ih (s-1) (by omega) (S.erase i) f (by omega)
        (by rw [hcard]; exact step 1 hd (by decide)) h'
      exact ht.trans (Nat.pow_le_pow_right (by omega) (by omega))
    by_contra bad
    have surj (i) (hi : i ∈ S) : Function.Surjective (f i) := (hf i hi).resolve_right bad
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have nontriv (j) (hj : j ∈ S) [Fintype (f j).ker] :
        ∃ y : (f j).ker, y ≠ 0 := by
      have ht := ker_size _ (surj j hj)
      have hc : 1 < Fintype.card (f j).ker := by
        apply Nat.lt_of_mul_lt_mul_left (a := p)
        rw [ht, mul_one]
        exact large
      exact Fintype.exists_ne_of_one_lt_card hc 0
    have drop (j) (hj : j ∈ S) :
        High (S.erase j) (fun k ↦ (f k).comp (f j).ker.subtype) a :=
      erase_zero (restrict H (f j).ker) hj (fun y ↦ y.property)
    have hspos : 1 ≤ s := by
      obtain ⟨y,hy⟩ := nontriv i hi
      have := length_ge (drop i hi) hy
      have := card_erase_of_mem hi
      omega
    apply independent_impossible ha hn hs hspos H surj
    intro j hj k hk hne
    apply independent _ _ (surj j hj)
    by_contra hind
    have hk' := mem_erase.mpr ⟨hne.symm, hk⟩
    have ht := erase_zero (drop j hj) hk' (fun y ↦
      not_not.mp (fun h ↦ hind ⟨y.val,y.property,h⟩))
    obtain ⟨y,hy⟩ := nontriv j hj
    have hl := length_ge ht hy
    have hc : ((S.erase j).erase k).card = S.card - 2 := by
      rw [card_erase_of_mem hk', card_erase_of_mem hj]
      omega
    have hd : 2 ≤ s := by omega
    have hlim := ih (s-2) (by omega) _ _ (by rw [hc]; omega)
      (by rw [hc]; exact step 2 hd (by decide)) ht
    apply bad
    rw [← ker_size _ (surj j hj), pow_succ, mul_comm]
    rw [show (s-2)/2+1 = s/2 by omega] at hlim
    exact Nat.mul_le_mul_right _ hlim

/-- The cardinality form of the rank theorem. In particular on a vector space of
dimension t the conclusion is equivalent to t ≤ floor(s/2)+1. -/
theorem cardinal_bound {n : ℕ} (f : A →+ (Fin n → ZMod p)) (ha : 2 ≤ a)
    (hn : n = 2*a+s) (hs : 3*s^2 ≤ n)
    (H : ∀ x : A, x ≠ 0 → a*p ≤ ∑ i, (f x i).val) :
    Fintype.card A ≤ p^(s/2+1) := by
  let g (i : Fin n) : A →+ ZMod p :=
    { toFun := fun x ↦ f x i
      map_zero' := congrFun (map_zero f) i
      map_add' := fun x y ↦ congrFun (map_add f x y) i }
  exact active_bound ha s univ g (by simpa using hn) (by simpa using hs) H

assert_kernel_only independent_impossible
assert_kernel_only active_bound
assert_kernel_only cardinal_bound
end EmptySimplexRank
