import TetraStereo.Gaussian.MatrixCutsPrefix
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Graviterra — slices of a tensor change of basis

The suffix transformation can be taken first. At a fixed transformed
suffix, the remaining change of basis acts invertibly on the entire
prefix. This identifies the vanishing of a slice in either frame.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear

variable {N n m : ℕ}

theorem split_run (M : Mat N) (x : Coords N (n+m)) (p : Word n) (t : Word m) :
    run (n+m) M x (Fin.append p t) =
      run n M (fun r => run m M (fun s => x (Fin.append r s)) t) p := by
  rw [run_apply, ← Equiv.sum_comp (Fin.appendEquiv (α := Site) n m),
    Fintype.sum_prod_type, run_apply]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [run_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s _
  change tp (n+m) M (Fin.append p t) (Fin.append r s) * x (Fin.append r s) =
    tp n M p r * (tp m M t s * x (Fin.append r s))
  simp only [tp_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right, mul_assoc]

def slice (F : Frame N) (x : Stage N (n+m)) (t : Word m) : Coords N n :=
  fun p => run m F.dual (fun s => read N (n+m) x (Fin.append p s)) t

theorem slice_coords (F : Frame N) (x : Stage N (n+m)) (t : Word m) (p : Word n) :
    F.coords (n+m) x (Fin.append p t) = run n F.dual (slice F x t) p :=
  split_run F.dual (read N (n+m) x) p t

theorem slice_zero (F : Frame N) (x : Stage N (n+m)) (t : Word m) :
    (∀ p : Word n, F.coords (n+m) x (Fin.append p t) = 0) ↔ slice F x t = 0 := by
  constructor
  · intro h
    have z : run n F.dual (slice F x t) = 0 :=
      funext fun p => (slice_coords F x t p).symm.trans (h p)
    have e := congrArg (run n F.basis) z
    rwa [run_mul, F.right, run_one, map_zero] at e
  intro z p
  simp [slice_coords, z]

#print axioms split_run
#print axioms slice_zero

end Graviterra.MatrixCuts
