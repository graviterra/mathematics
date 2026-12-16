import TetraStereo.Combinatorics.ActiveCubic

/-! # Quadratic moment relations specialize with unchanged support

For a fixed relation and integral labels, a common denominator produces
one integer weighting that works for every sufficiently large modulus.
-/
namespace Zakharov.Lattice
open Finset EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι]

def squarePadded (l : List (Fin 5)) (_h : l.length < 3) : Sym (Option (Fin 5)) 2 :=
  ⟨(↑(l.map some) : Multiset (Option (Fin 5))) + Multiset.replicate (2-l.length) none,
    by simp; omega⟩

theorem squareAt.padded_eq (x : Fin 5 → ℤ) (l : List (Fin 5)) (h : l.length < 3) :
    squareAt x (squarePadded l h) = ((l.map x).prod : ℤ) := by
  simp [squareAt,squarePadded,List.map_map,Function.comp_def]

theorem squareAt.specialize {X : Configuration ι 5} {w : ι → ℚ}
    (h : ∑ i, w i • squareAt (X i) = 0) :
    ∃ (D : ℕ) (u : ι → ℤ), 0 < D ∧ (∀ i, (u i : ℚ) = D * w i) ∧
      (∀ p : ℕ, Kills (reduce p X) (fun i => (u i : ZMod p)) 3) ∧
      ∀ p : ℕ, (∑ i, (u i).natAbs) < p → ∀ i, (u i : ZMod p) = 0 ↔ w i = 0 := by
  let D := ∏ i, (w i).den
  have pos : 0 < D := prod_pos (fun _ _ => Rat.den_pos _)
  have coeff (i) : ∃ a : ℤ, (a : ℚ) = D * w i := by
    obtain ⟨t,ht⟩ := dvd_prod_of_mem (fun j => (w j).den) (mem_univ i)
    refine ⟨(t : ℤ) * (w i).num,?_⟩
    change D = _ at ht
    rw [ht,Nat.cast_mul,mul_comm ((w i).den : ℚ),mul_assoc,Rat.den_mul_eq_num,
      Int.cast_mul,Int.cast_natCast]
  choose u hu using coeff
  refine ⟨D,u,pos,hu,?_,?_⟩
  · intro p l hl
    have hc := congrFun h (squarePadded l (by omega))
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,padded_eq,Pi.zero_apply] at hc
    have zero : ∑ i, u i * (l.map (X i)).prod = 0 := by
      apply Int.cast_injective (α:=ℚ)
      simp only [Int.cast_sum,Int.cast_mul,hu,mul_assoc,←mul_sum,hc,mul_zero,Int.cast_zero]
    have cast (i) : ((l.map (X i)).prod : ℤ) = (mon l (reduce p X i) : ZMod p) := by
      clear zero hc hl
      induction l with
      | nil => simp [mon]
      | cons a l ih =>
        simp only [mon,List.map_cons,List.prod_cons,Int.cast_mul,reduce] at ih ⊢
        rw [ih]
    simpa only [Int.cast_sum,Int.cast_mul,cast,Int.cast_zero] using
      congrArg (fun t : ℤ => (t : ZMod p)) zero
  · intro p hp i
    have nz : (D : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have equ : u i = 0 ↔ w i = 0 := by
      rw [← Int.cast_eq_zero (α:=ℚ),hu,mul_eq_zero]
      exact or_iff_right nz
    rw [← equ]
    constructor
    · intro eq
      by_contra ne
      have div := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq
      have le := Int.natAbs_le_of_dvd_ne_zero div ne
      rw [Int.natAbs_natCast] at le
      exact hp.not_ge (le.trans (single_le_sum (f:=fun i => (u i).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ i)))
    · intro e
      rw [e,Int.cast_zero]

assert_kernel_only squareAt.specialize
#print axioms Zakharov.Lattice.squareAt.specialize
end Zakharov.Lattice
