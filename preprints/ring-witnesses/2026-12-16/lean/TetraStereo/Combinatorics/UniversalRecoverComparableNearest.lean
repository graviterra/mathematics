import TetraStereo.Combinatorics.UniversalRecoverComparable

/-!
# All nearest words with a prescribed longer period

For a nonempty ring, the q choices of flipped residue enumerate without
duplication the primitive q-words nearest to a fixed shorter-period word.
-/
namespace TetraStereo.Combinatorics.Universal.Recover
open Finset

variable {n p q : ℕ} {x y : ℕ → Bool}

theorem flip_injective (q : ℕ) (x : ℕ → Bool) :
    Function.Injective (fun a : Fin q => flipResidue q a.val x) := by
  intro a b e
  have h := (flip_diff q a.val a.val x).mpr rfl
  change flipResidue q a.val x = flipResidue q b.val x at e
  rw [e,flip_diff,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at h
  exact Fin.ext h

theorem comparable_nearest_iff (hx : Word p x) (pq : p ∣ q) (lt : p < q)
    (qn : q ∣ n) (hn : 0 < n) :
    Primitive q y ∧ mismatch n x y = n/q ↔
      ∃! a : Fin q, y = flipResidue q a.val x := by
  constructor
  · rintro ⟨hy,e⟩
    have block := mismatch_repeat hx hy.1 pq dvd_rfl (n/q)
    rw [Nat.div_mul_cancel qn,e] at block
    have pos : 0 < n/q := Nat.div_pos (Nat.le_of_dvd hn qn) (by omega)
    have one : mismatch q x y = 1 :=
      Nat.eq_of_mul_eq_mul_left pos (block.symm.trans (Nat.mul_one _).symm)
    obtain ⟨a,eq⟩ := card_eq_one.mp one
    have ha : a < q := mem_range.mp (mem_filter.mp (show a ∈
        (range q).filter (fun i => x i ≠ y i) by rw [eq]; exact mem_singleton_self _)).1
    have flip : y = flipResidue q a x := by
      funext i
      have iff : x i ≠ y i ↔ i % q = a := by
        have mem : i % q ∈ (range q).filter (fun i => x i ≠ y i) ↔ i % q = a := by
          rw [eq,mem_singleton]
        rwa [mem_filter,mem_range,and_iff_right (Nat.mod_lt _ (by omega : 0 < q)),
          ← hy.1.1,hx.1 (i%q),Nat.mod_mod_of_dvd i pq,← hx.1] at mem
      simp only [flipResidue,Nat.mod_eq_of_lt ha,← iff]
      cases x i <;> cases y i <;> decide
    refine ⟨⟨a,ha⟩,flip,fun b f => flip_injective q x (f.symm.trans flip)⟩
  rintro ⟨a,rfl,_⟩
  exact ⟨flip_primitive hx pq lt a,flip_gap hx pq lt qn a⟩

theorem comparable_nearest_bijective (hx : Word p x) (pq : p ∣ q) (lt : p < q)
    (qn : q ∣ n) (hn : 0 < n) :
    Function.Bijective (fun a : Fin q =>
      (⟨flipResidue q a.val x, flip_primitive hx pq lt a, flip_gap hx pq lt qn a⟩ :
       {y // Primitive q y ∧ mismatch n x y = n/q})) := by
  constructor
  · intro a b e
    exact flip_injective q x (congrArg Subtype.val e)
  rintro ⟨y,hy⟩
  obtain ⟨a,e,_⟩ := (comparable_nearest_iff hx pq lt qn hn).mp hy
  exact ⟨a,Subtype.ext e.symm⟩

assert_kernel_only flip_injective
assert_kernel_only comparable_nearest_iff
assert_kernel_only comparable_nearest_bijective
end TetraStereo.Combinatorics.Universal.Recover
