import TetraStereo.Combinatorics.ShortParityCube
import TetraStereo.ZakharovEdel

/-! # Two admissible ways to complete a square of triangular fibers

The transverse triangle at a corner is twice the coordinate simplex.
The face center can carry either a shifted copy of that triangle, or a
negative double. The proofs work directly with intrinsic signed averages.
-/
namespace Zakharov.ParityCube
open Finset Edel
variable {ι : Type} {w : Comparison ι} {t x y : Row ι}

private theorem gt_avg (hx : w.agrees x) (b : ℤ)
    (lo : ∀ i, b ≤ x (w.left i)) (gt : ∃ i, b < x (w.left i)) : b < avg w x := by
  obtain ⟨i,hi⟩ := gt
  have lt : ∑ _ : Fin w.len, b < ∑ j, x (w.left j) :=
    sum_lt_sum (fun j _ => lo j) ⟨i,mem_univ _,hi⟩
  change ∑ i, x (w.left i) = (w.len : ℤ) * avg w x at hx
  simp only [hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lt
  exact lt_of_mul_lt_mul_left lt (Int.natCast_nonneg _)

private theorem lt_avg (hx : w.agrees x) (b : ℤ)
    (hi : ∀ i, x (w.left i) ≤ b) (lt : ∃ i, x (w.left i) < b) : avg w x < b := by
  obtain ⟨i,hi'⟩ := lt
  have h : ∑ j, x (w.left j) < ∑ _ : Fin w.len, b :=
    sum_lt_sum (fun j _ => hi j) ⟨i,mem_univ _,hi'⟩
  change ∑ i, x (w.left i) = (w.len : ℤ) * avg w x at hx
  simp only [hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact lt_of_mul_lt_mul_left h (Int.natCast_nonneg _)

private theorem mix (ht : w.agrees t) (hb : ∀ i, -1 ≤ t (w.left i) ∧ t (w.left i) ≤ 1)
    (h : ¬ Fixed w t) :
    avg w t = 0 ∧ (∃ i, t (w.left i) ≠ 0) ∧ (∃ j, t (w.left j) = 0) := by
  constructor
  · by_contra hn
    apply h
    rcases extreme ht hb hn with H|H <;> exact fun i j => (H i).trans (H j).symm
  constructor
  · by_contra! he
    exact h fun i j => (he i).trans (he j).symm
  · by_contra! he
    exact h (two ht (-1) 1 fun i => by have := he i; have := hb i; omega)

def Shift (t x y : ℤ) : Prop :=
  (t = 0 ∧ -1 ≤ x ∧ -1 ≤ y ∧ x+y ≤ 0 ∧ (x-1)%2 = 0 ∧ (y-1)%2 = 0) ∨
  ((t = -1 ∨ t = 1) ∧ 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 2 ∧ x%2 = 0 ∧ y%2 = 0)

theorem shifted (ht : w.agrees t) (hx : w.agrees x) (hy : w.agrees y)
    (hs : ∀ i, Shift (t (w.left i)) (x (w.left i)) (y (w.left i))) : Fixed w t := by
  unfold Shift at hs
  by_contra hn
  obtain ⟨h0,⟨j,hj⟩,⟨k,hk⟩⟩ := mix ht (fun i => by have := hs i; omega) hn
  have gx := gt_avg hx (-1) (fun i => by have := hs i; omega) ⟨j,by have := hs j; omega⟩
  have gy := gt_avg hy (-1) (fun i => by have := hs i; omega) ⟨j,by have := hs j; omega⟩
  have ls := lt_avg (hx.plus hy) 2 (fun i => by have := hs i; omega)
    ⟨k,by have := hs k; omega⟩
  have px : 2 ∣ avg w (fun a => x a + t a) - 1 :=
    residue _ _ fun i => by have := hs i; omega
  have py : 2 ∣ avg w (fun a => y a + t a) - 1 :=
    residue _ _ fun i => by have := hs i; omega
  simp only [avg_add] at ls px py
  omega

def DoublePair (t x y : ℤ) : Prop :=
  -2 ≤ x ∧ x ≤ 2 ∧ x%2 = 0 ∧ (t ≠ 0 → 0 ≤ x) ∧ (x = 2 → (y+2*t-2)%4 = 0)

def Double (t x y : ℤ) : Prop :=
  (-1 ≤ t ∧ t ≤ 1) ∧ DoublePair t x y ∧ DoublePair t y (2-x-y) ∧ DoublePair t (2-x-y) x

private theorem step (h0 : avg w t = 0) (hj : ∃ j, t (w.left j) ≠ 0)
    (hx : w.agrees x) (hs : ∀ i, DoublePair (t (w.left i)) (x (w.left i)) (y (w.left i))) :
    0 ≤ avg w x ∧ 2 ∣ avg w x ∧ (avg w x = 2 → avg w y ≠ 0) := by
  obtain ⟨j,hj⟩ := hj
  have gx := gt_avg hx (-2) (fun i => (hs i).1) ⟨j,by have := (hs j).2.2.2.1 hj; omega⟩
  have px : 2 ∣ avg w x - 0 := residue _ _ fun i => by simpa using (hs i).2.2.1
  refine ⟨by omega,by omega,fun he => ?_⟩
  have same (i) : x (w.left i) = 2 := by
    by_contra hn
    have := lt_avg hx 2 (fun k => (hs k).2.1) ⟨i,lt_of_le_of_ne (hs i).2.1 hn⟩
    omega
  have py : 4 ∣ avg w (fun a => y a + 2 * t a) - 2 :=
    residue _ _ fun i => (hs i).2.2.2.2 (same i)
  have ea : avg w (fun a => 2 * t a) = 2 * avg w t := by
    simp [avg,mul_sum,mul_left_comm]
  rw [avg_add,ea] at py
  omega

theorem doubled (ht : w.agrees t) (hx : w.agrees x) (hy : w.agrees y)
    (hs : ∀ i, Double (t (w.left i)) (x (w.left i)) (y (w.left i))) : Fixed w t := by
  by_contra hn
  obtain ⟨h0,hj,_⟩ := mix ht (fun i => (hs i).1) hn
  let z : Row ι := fun a => 2 - x a - y a
  have hz : w.agrees z := by
    apply (((w.constant 2).plus (hx.scale (-1))).plus (hy.scale (-1))).congr
    intro i
    simp [z,sub_eq_add_neg]
  have ez : avg w z = 2 - avg w x - avg w y := by
    simp [avg,z,mul_sub,sum_sub_distrib,← sum_mul,w.mass]
  have ax := step (y:=y) h0 hj hx (fun i => (hs i).2.1)
  have ay := step (y:=z) h0 hj hy (fun i => (hs i).2.2.1)
  have az := step (y:=x) h0 hj hz (fun i => (hs i).2.2.2)
  omega

assert_kernel_only shifted
assert_kernel_only doubled
end Zakharov.ParityCube
