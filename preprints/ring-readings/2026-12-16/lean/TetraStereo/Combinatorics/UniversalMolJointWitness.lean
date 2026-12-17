import TetraStereo.Combinatorics.UniversalMolJointOriented
import TetraStereo.Combinatorics.UniversalMolSpatialAlgebraicGuard
import TetraStereo.Combinatorics.UniversalChoiceStereo

/-!
# An intrinsic scalar for a witness of every satisfiable finite request

The sampling theorem supplies an algebraic placement. Even if a
different solution was transcendental, one can select a solution
with a single generator and isolate it by a rational formula.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
open HexagonStrip Lens.Transport
open IntermediateField

variable {I : Type}

open Universal Axis HexagonCage

theorem expr_at {t x : ℝ} (ht : IsAlgebraic ℚ t) (hx : x ∈ adjoin ℚ {t}) :
    ∃ e : Expr Unit, e.eval (fun _ => t) = x := by
  change x ∈ (adjoin ℚ {t}).toSubalgebra at hx
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic ht] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain rfl : x = t := h
    exact ⟨.var (),rfl⟩
  | algebraMap r => exact ⟨.rat r,rfl⟩
  | add _ _ _ _ a b =>
    obtain ⟨a,rfl⟩ := a
    obtain ⟨b,rfl⟩ := b
    exact ⟨a+b,rfl⟩
  | mul _ _ _ _ a b =>
    obtain ⟨a,rfl⟩ := a
    obtain ⟨b,rfl⟩ := b
    exact ⟨a*b,rfl⟩

theorem alg_table {p : I → V} (alg : ∀ i j, IsAlgebraic ℚ (p i j)) (i j : I) :
    IsAlgebraic ℚ (sqTable p i j) := by
  simp only [sqTable,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
  apply mem_algebraicClosure_iff.mp
  apply (algebraicClosure ℚ ℝ).sum_mem
  intro k _
  exact (algebraicClosure ℚ ℝ).pow_mem ((algebraicClosure ℚ ℝ).sub_mem
    (mem_algebraicClosure_iff.mpr (alg i k)) (mem_algebraicClosure_iff.mpr (alg j k))) 2

variable [Fintype I]

theorem algebraic_solution (cs : List (Constraint I)) (sat : ∃ p, Realizes cs p) :
    ∃ p, Realizes cs p ∧ ∀ i j, IsAlgebraic ℚ (sqTable p i j) := by
  classical
  obtain ⟨_,_,⟨x,hx,_⟩,all⟩ := (Choice.stereo_exact Finset.univ.toList cs
    (by simp)).mp sat
  exact ⟨_,(all x hx).1,alg_table (all x hx).2⟩

theorem intrinsic_witness (cs : List (Constraint I)) :
    (∃ p, Realizes cs p) ↔
    ∃ (p : I → V) (v : ℝ) (w : I → ℕ) (b : Word I ℝ) (t : ℝ) (g : Formula Unit),
      Realizes cs p ∧ Marked p v ∧ (∀ i, 0 < w i) ∧
      0 < b.d ∧ 0 < b.h ∧ Proper p b.coords ∧
      t = v + pool (sqTable p) w ∧ IsAlgebraic ℚ t ∧
      (∀ ρ, g.Holds ρ ↔ ρ () = t) ∧
      ∀ F : IntermediateField ℚ ℝ, t ∈ F ↔ Written F b := by
  refine ⟨fun h => ?_,fun ⟨p,_,_,_,_,_,r,_⟩ => ⟨p,r⟩⟩
  obtain ⟨p,hp,alg⟩ := algebraic_solution cs h
  obtain ⟨v,w,b,m,pos,hd,hh,pr,ha,e⟩ := single_scalar p hp.1 alg
  obtain ⟨g,hg⟩ := Hinge.alg_exact (Expr.var ()) ha
  exact ⟨p,v,w,b,_,g,hp,m,pos,hd,hh,pr,rfl,ha,hg,e⟩

assert_kernel_only expr_at
assert_kernel_only alg_table
assert_kernel_only algebraic_solution
assert_kernel_only intrinsic_witness
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
