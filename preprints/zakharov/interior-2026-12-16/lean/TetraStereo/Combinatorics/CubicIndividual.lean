import TetraStereo.Combinatorics.CubicContract
import TetraStereo.Combinatorics.CubicKernel
import TetraStereo.Combinatorics.CubicSpan

/-! # Three independent annihilators force vanishing term by term -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}


theorem individual (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hq : Site b F q) {c : Fin n → ℚ} {T : Quartic5}
    (off : ∀ i, i ∉ F → c i = 0)
    (lift : T = rationalColumn q + ∑ i, c i • vertexColumn b i)
    (big : 3 ≤ Module.finrank ℚ (LinearMap.ker (contract T)))
    (f : Form5) (van : contract T f = 0) :
    ∀ j, markWeight b F q c f j = 0 := by
  obtain ⟨k,hX,fresh,inside⟩ := interior_project ho hu hq
  have hd := mark_contract off lift f van k
  intro j
  by_contra nz
  let g : Form5 →ₗ[ℚ] ℚ := valueAt (j.elim q (fun i => fun l => b l i.val))
  obtain ⟨u,mem,_,ug,_,une,read⟩ := cubic_kernel big g k
  have he := mark_contract off lift u (LinearMap.mem_ker.mp mem) k
  have ej : markWeight b F q c u j = 0 := by
    cases j with
    | none => exact ug
    | some i => exact mul_eq_zero_of_right _ ug
  have zero := CubicRel.line hX fresh inside hd he j nz ej
  apply une
  apply hd.span hX fresh (fun eq => nz (congrFun eq j)) (omitForm k u)
  intro i hi
  rw [← read (fun l => b l i.val)]
  have zz : c i.val * valueAt (fun l => b l i.val) u = 0 := congrFun zero (some i)
  exact (mul_eq_zero.mp zz).resolve_left (fun e => hi (mul_eq_zero_of_left e _))

assert_kernel_only individual
#print axioms Zakharov.Lattice.individual
end Zakharov.Lattice
