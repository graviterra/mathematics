import TetraStereo.Combinatorics.LiftSectionTransfer
import TetraStereo.Combinatorics.ShortRational
import TetraStereo.Combinatorics.RatioSpan

/-! # Simultaneous reduction of a cubic relation and a represented marker

Both sets of integer coefficients and the two positive scalings are
chosen over the rationals, independently of the large prime.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {X : Configuration ι 4} {q : Fin 4 → ℤ}
  {h β : ι → ℚ}

theorem interior_eval (ev : ∑ i, β i • rationalColumn (X i) = rationalColumn q) :
    ∃ (B : ι → ℤ) (D : ℕ), 0 < D ∧ (∀ i, (B i : ℚ) = D * β i) ∧
      ∀ (p : ℕ) [Fact p.Prime], (D : ZMod p) ≠ 0 →
        Ratio.Eval (reduce p X) (fun j => (q j : ZMod p)) (fun i => (D : ZMod p)⁻¹ * B i) := by
  let U (i : Option ι) := i.elim q X
  let c (i : Option ι) : ℚ := i.elim (-1) β
  have sum : ∑ i, c i • rationalColumn (U i) = 0 := by
    rw [Fintype.sum_option]
    change (-1 : ℚ) • rationalColumn q + ∑ i, β i • rationalColumn (X i) = 0
    rw [ev,neg_one_smul,neg_add_cancel]
  obtain ⟨D,u,pos,coeff,kill,_⟩ := rationalColumn.specialize sum
  have cn : u none = -(D : ℤ) := by
    apply Int.cast_injective (α:=ℚ)
    simp [coeff,c]
  refine ⟨fun i => u (some i),D,pos,fun i => coeff (some i),?_⟩
  intro p _ nz l hl
  have he := kill p l (by omega)
  simp only [Fintype.sum_option,cn,Int.cast_neg,Int.cast_natCast,neg_mul] at he
  have eq : ∑ i, (u (some i) : ZMod p) * mon l (reduce p X i) =
      (D : ZMod p) * mon l (fun j => (q j : ZMod p)) := neg_add_eq_zero.mp he |>.symm
  simp only [mul_assoc,←mul_sum,eq,inv_mul_cancel_left₀ nz]

theorem interior_reduce_exact (hu : UnitConfig X) (fresh : ∀ i, X i ≠ q)
    (kill : ∑ i, h i • rationalColumn (X i) = 0) (ne : h ≠ 0)
    (ev : ∑ i, β i • rationalColumn (X i) = rationalColumn q) :
    ∃ (H B : ι → ℤ) (E D N : ℕ), 0 < E ∧ 0 < D ∧
      (∀ i, (H i : ℚ) = E * h i) ∧ (∀ i, (B i : ℚ) = D * β i) ∧
      ∀ p > N, ∀ [Fact p.Prime], Hollow p (reduce p X) ∧
        (∀ i, reduce p X i ≠ fun j => (q j : ZMod p)) ∧
        Kills (reduce p X) (fun i => (H i : ZMod p)) 4 ∧
        (fun i => (H i : ZMod p)) ≠ 0 ∧ (D : ZMod p) ≠ 0 ∧
        Ratio.Eval (reduce p X) (fun j => (q j : ZMod p)) (fun i => (D : ZMod p)⁻¹ * B i) := by
  obtain ⟨E,H,ep,coef,rel,keep⟩ := rationalColumn.specialize kill
  obtain ⟨B,D,dp,bc,eval⟩ := interior_eval ev
  obtain ⟨M,red⟩ := finite_eventual_reduction hu
  choose j hj using fun i => Function.ne_iff.mp (fresh i)
  let A (i) := X i (j i) - q (j i)
  refine ⟨H,B,E,D,M+D+(∑ i, (H i).natAbs)+(∑ i, (A i).natAbs),ep,dp,coef,bc,?_⟩
  intro p hp pr
  have nz : (D : ZMod p) ≠ 0 := by
    intro eq
    have := Nat.le_of_dvd dp ((ZMod.natCast_eq_zero_iff _ _).mp eq)
    omega
  refine ⟨red p (by omega) pr.out,?_,rel p,?_,nz,eval p nz⟩
  · intro i eq
    have div : (p : ℤ) ∣ A i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      unfold A
      rw [Int.cast_sub,sub_eq_zero]
      exact congrFun eq (j i)
    have le := Int.natAbs_le_of_dvd_ne_zero div (sub_ne_zero.mpr (hj i))
    rw [Int.natAbs_natCast] at le
    have bound := single_le_sum (f:=fun i => (A i).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hsum : p ≤ ∑ i, (A i).natAbs := le.trans bound
    omega
  · intro eq
    exact ne (funext (fun i => (keep p (by omega) i).mp (congrFun eq i)))

theorem interior_reduce (hu : UnitConfig X) (fresh : ∀ i, X i ≠ q)
    (kill : ∑ i, h i • rationalColumn (X i) = 0) (ne : h ≠ 0)
    (ev : ∑ i, β i • rationalColumn (X i) = rationalColumn q) :
    ∃ (H B : ι → ℤ) (D N : ℕ), ∀ p > N, ∀ [Fact p.Prime], Hollow p (reduce p X) ∧
      (∀ i, reduce p X i ≠ fun j => (q j : ZMod p)) ∧
      Kills (reduce p X) (fun i => (H i : ZMod p)) 4 ∧
      (fun i => (H i : ZMod p)) ≠ 0 ∧ (D : ZMod p) ≠ 0 ∧
      Ratio.Eval (reduce p X) (fun j => (q j : ZMod p)) (fun i => (D : ZMod p)⁻¹ * B i) := by
  obtain ⟨H,B,_,D,N,_,_,_,_,good⟩ := interior_reduce_exact hu fresh kill ne ev
  exact ⟨H,B,D,N,good⟩

assert_kernel_only interior_eval
assert_kernel_only interior_reduce_exact
assert_kernel_only interior_reduce
#print axioms Zakharov.Lattice.interior_reduce
end Zakharov.Lattice
