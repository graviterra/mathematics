import TetraStereo.Combinatorics.InteriorResult

/-! # A single space of cubic relations after adjoining a point in the hull -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

open Interior
variable {ι : Type} [Fintype ι] {X : Configuration ι 4} {y : Fin 4 → ℤ}

def CubicRel (X : Configuration ι 4) (y : Fin 4 → ℤ) (d : Option ι → ℚ) : Prop :=
  d none • rationalColumn y + ∑ i, d (some i) • rationalColumn (X i) = 0

theorem cubic_old_full (hu : UnitConfig X) {w : ι → ℚ}
    (kill : ∑ i, w i • rationalColumn (X i) = 0) (ne : w ≠ 0) (i : ι) : w i ≠ 0 := by
  obtain ⟨N,hN⟩ := finite_eventual_reduction hu
  obtain ⟨_,H,_,_,red,keep⟩ := rationalColumn.specialize kill
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N + (∑ j, (H j).natAbs) + 1)
  letI := Fact.mk pr
  have eq := keep p (by omega)
  have nz : (fun i => (H i : ZMod p)) ≠ 0 := by
    intro bad
    exact ne (funext fun j => (eq j).mp (congrFun bad j))
  exact mt (eq i).mpr (Ratio.full_support (hN p (by omega) pr) (red p) nz i)

variable {d e : Option ι → ℚ}

theorem CubicRel.old (hd : CubicRel X y d) (hz : d none = 0) :
    ∑ i, d (some i) • rationalColumn (X i) = 0 := by
  simpa [CubicRel,hz] using hd

theorem CubicRel.sub (hd : CubicRel X y d) (he : CubicRel X y e) (a : ℚ) :
    CubicRel X y (fun i => d i - a * e i) := by
  unfold CubicRel at *
  simp only [sub_smul,mul_smul,sum_sub_distrib,←smul_sum]
  rw [sub_add_sub_comm,hd,←smul_add,he,smul_zero,sub_zero]

theorem old_or_zero {ι : Type} {d : Option ι → ℚ} (hz : d none = 0) :
    (fun i => d (some i)) ≠ 0 ∨ d = 0 := by
  by_cases h : (fun i => d (some i)) = 0
  · right
    funext i
    cases i with
    | none => exact hz
    | some j => exact congrFun h j
  exact .inl h

theorem CubicRel.line (hu : UnitConfig X) (fresh : ∀ i, X i ≠ y)
    (inside : ConvexReading (fun i => column (X i)) (column y))
    (hd : CubicRel X y d) (he : CubicRel X y e)
    (j : Option ι) (nz : d j ≠ 0) (z : e j = 0) : e = 0 := by
  have cancel {f : Option ι → ℚ} (hf : CubicRel X y f) (nf : f none = 0)
      (no : d none ≠ 0 ∨ f j = 0 ∧ d none = 0) : f = 0 := by
    rcases old_or_zero nf with non|done
    · rcases no with hi|⟨fj,dn⟩
      · exact (hi (cubic_marker_independence hu fresh inside (hf.old nf) non
          (fun i => d (some i)) (d none) hd)).elim
      cases j with
      | none => exact (nz dn).elim
      | some i => exact (cubic_old_full hu (hf.old nf) non i fj).elim
    exact done
  by_cases h : d none = 0
  · have e0 := cubic_marker_independence hu fresh inside (hd.old h)
      ((old_or_zero h).resolve_right (fun bad => nz (congrFun bad j)))
      (fun i => e (some i)) (e none) he
    exact cancel he e0 (.inr ⟨z,h⟩)
  let a := e none / d none
  have eq := cancel (he.sub hd a) (sub_eq_zero.mpr (div_mul_cancel₀ _ h).symm) (.inl h)
  have az : a = 0 := (mul_eq_zero.mp ((sub_eq_zero.mp (congrFun eq j)).symm.trans z)).resolve_right nz
  funext i
  simpa [az] using congrFun eq i

assert_kernel_only cubic_old_full
assert_kernel_only CubicRel.line
#print axioms Zakharov.Lattice.CubicRel.line
end Zakharov.Lattice
