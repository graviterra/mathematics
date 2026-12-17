import TetraStereo.Combinatorics.InteriorAction
import TetraStereo.Combinatorics.InteriorCount
import TetraStereo.Combinatorics.InteriorExtreme
import TetraStereo.Combinatorics.InteriorFrame

/-! # Cubic separation throughout the convex hull in dimension four

A nonzero relation on the old cubic columns and a cubic representation
of a new integral point imply incompatible bounds on the number of labels.
The point may be on the boundary and the convex weights may be zero.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

open Interior
variable {ι : Type} [Fintype ι] {X : Configuration ι 4} {y : Fin 4 → ℤ} {h : ι → ℚ}

theorem cubic_separation (hu : UnitConfig X) (fresh : ∀ i, X i ≠ y)
    (inside : ConvexReading (fun i => column (X i)) (column y))
    (kill : ∑ i, h i • rationalColumn (X i) = 0) (ne : h ≠ 0)
    (β : ι → ℚ) : ∑ i, β i • rationalColumn (X i) ≠ rationalColumn y := by
  intro ev
  obtain ⟨H,B,D,N,g⟩ := interior_reduce hu fresh kill ne ev
  have good : Good X y H B D N := g
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N+1)
  letI := Fact.mk pr
  obtain ⟨hv,dis,zero,nz,_,hw⟩ := g p hp
  have high := hw.fourteen hv dis zero nz
  have low := good.action.thirteen (fun _ => by simp [column]) good.distinct (unit_extreme hu)
    (fun S size => real_frame hw hv dis zero nz S size.le) inside
  omega

theorem cubic_marker_independence (hu : UnitConfig X) (fresh : ∀ i, X i ≠ y)
    (inside : ConvexReading (fun i => column (X i)) (column y))
    (kill : ∑ i, h i • rationalColumn (X i) = 0) (ne : h ≠ 0) (β : ι → ℚ) (c : ℚ)
    (eq : c • rationalColumn y + ∑ i, β i • rationalColumn (X i) = 0) : c = 0 := by
  by_contra nc
  apply cubic_separation hu fresh inside kill ne (fun i => -c⁻¹ * β i)
  rw [←neg_eq_iff_add_eq_zero] at eq
  simp only [mul_smul (-c⁻¹)]
  rw [←smul_sum,←eq,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ nc]

assert_kernel_only cubic_separation
assert_kernel_only cubic_marker_independence
#print axioms Zakharov.Lattice.cubic_separation
end Zakharov.Lattice
