import TetraStereo.Combinatorics.UniversalRecoverSparse
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! # Decimating the largest period and distinguishing the remaining blocks -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Reading
open Finset Sparse

variable {m p q s : ℕ}

def pos (p i : ℕ) [NeZero p] : Fin p := ⟨i % p, Nat.mod_lt _ (NeZero.pos _)⟩

def stride (m s p : ℕ) [NeZero p] (i : Fin m) : Fin p := pos p (s*i.val)

theorem onto [NeZero p] (c : p.Coprime s) :
    Function.Surjective (stride p s p) := by
  apply Finite.surjective_of_injective
  intro i j e
  have h : i.val % p = j.val % p :=
    Nat.ModEq.cancel_left_of_coprime c (show s*i.val ≡ s*j.val [MOD p] from
      congrArg Fin.val e)
  rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at h
  exact Fin.ext h

/-- A shared trace of length at least p+q−1 must be constant. -/
theorem no_overlap [NeZero p] [NeZero q] (c : p.Coprime s) (pq : p.Coprime q)
    (len : p + q - 1 ≤ m) (u : Fin p → Bool) (v : Fin q → Bool)
    (h : ∀ i : Fin m, u (stride m s p i) = v (stride m s q i)) :
    ∀ a b, u a = u b := by
  let trace := fun (t : ℕ) [NeZero t] (w : Fin t → Bool) =>
    List.ofFn (fun i : Fin m => w (stride m s t i))
  have period (t : ℕ) [NeZero t] (w : Fin t → Bool) : (trace t w).HasPeriod t := by
    apply List.hasPeriod_iff_getElem?.mpr
    intro i hi
    simp only [trace,List.length_ofFn] at hi
    have a : i < m := by omega
    have b : i+t < m := by omega
    rw [getElem?_pos _ _ (by simpa [trace] using a),
        getElem?_pos _ (i+t) (by simpa [trace] using b)]
    simp only [trace,List.getElem_ofFn,stride,pos,Nat.mul_add,Nat.add_mul_mod_self_right]
  have same : trace p u = trace q v := congrArg List.ofFn (funext h)
  have right := period q v
  rw [← same] at right
  have per := (period p u).gcd right (by simpa [trace,pq.gcd_eq_one] using len)
  rw [pq.gcd_eq_one] at per
  have get (a : Fin p) : (trace p u)[0]? = some (u a) := by
    obtain ⟨i,rfl⟩ := onto c a
    have t := NeZero.pos q
    have x : i.val < (trace p u).length := by simp [trace]; omega
    have e := List.HasPeriod.getElem?_mod 1 i.val _ per x
    rw [Nat.mod_one,getElem?_pos _ i.val x] at e
    simpa only [trace,List.getElem_ofFn,stride] using e
  exact fun a b => Option.some.inj ((get a).symm.trans (get b))

theorem exact_stride [NeZero p] [NeZero q] (c : p.Coprime s) (pq : p.Coprime q)
    (len : p + q - 1 ≤ m) : Separates 1 (stride m s p) (stride m s q) := by
  rintro u v ⟨a,b,ne⟩ _
  apply card_pos.mpr
  by_contra! h
  apply ne (no_overlap c pq len u v ?_ a b)
  intro i
  by_contra e
  exact notMem_empty i (h ▸ mem_filter.mpr ⟨mem_univ i,e⟩)

theorem hidden_stride [NeZero p] [NeZero s] (c : p.Coprime s) (len : p ≤ m) :
    Separates 1 (stride m s p) (stride m s s) := by
  rintro u v ⟨a,b,ne⟩ _
  apply card_pos.mpr
  by_contra! h
  have f (j : Fin p) : u j = v (pos s 0) := by
    obtain ⟨i,rfl⟩ := onto c j
    let r : Fin m := ⟨i.val,lt_of_lt_of_le i.isLt len⟩
    have z : stride m s s r = pos s 0 := Fin.ext (by simp [pos,stride])
    rw [← z]
    by_contra e
    have x : r ∈ univ.filter (fun l => u (stride m s p l) ≠ v (stride m s s l)) :=
      mem_filter.mpr ⟨mem_univ _,e⟩
    rw [h] at x
    exact notMem_empty _ x
  exact ne ((f a).trans (f b).symm)

assert_kernel_only onto
assert_kernel_only no_overlap
assert_kernel_only exact_stride
assert_kernel_only hidden_stride
end Reading
end TetraStereo.Combinatorics.Universal.Recover
