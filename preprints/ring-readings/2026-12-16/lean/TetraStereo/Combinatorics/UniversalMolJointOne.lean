import TetraStereo.Combinatorics.UniversalMolJointMinimum
import TetraStereo.Combinatorics.UniversalMolJointWitness
import TetraStereo.Combinatorics.UniversalMolJointUni

/-!
# A single variable suffices to certify any feasible finite request

All certificate data are rational expressions in one variable. An
optional rational formula pins its value, including the required
real embedding. No bound on finding these expressions is implied.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
open HexagonStrip Lens.Transport
open IntermediateField

variable {I : Type}

open Axis HexagonCage Universal

theorem word_expr {t : ℝ} (ht : IsAlgebraic ℚ t)
    {b : Word I ℝ} (h : Written (adjoin ℚ {t}) b) :
    ∃ (w : Word I (Expr Unit)) (r s : Expr Unit), w.eval t = b ∧
      r.eval (fun _ => t) = b.d⁻¹ ∧ s.eval (fun _ => t) = b.h⁻¹ := by
  obtain ⟨hd,hh,ha,hy,hz⟩ := h
  obtain ⟨d,ed⟩ := expr_at ht hd
  obtain ⟨f,ef⟩ := expr_at ht hh
  obtain ⟨r,er⟩ := expr_at ht ((adjoin ℚ {t}).inv_mem hd)
  obtain ⟨s,es⟩ := expr_at ht ((adjoin ℚ {t}).inv_mem hh)
  choose a ea using fun i => expr_at ht (ha i)
  choose y ey using fun i => expr_at ht (hy i)
  choose z ez using fun i => expr_at ht (hz i)
  refine ⟨⟨d,f,a,y,z⟩,r,s,?_,er,es⟩
  simp only [Word.eval,ed,ef,ea,ey,ez]

variable {n : ℕ} (cs : List (Constraint (Fin n)))

/-- This predicate records the exact relationship between the intrinsic
scalar, the selected pose and the rational certificate. -/
def FromPose (p : Fin n → V) (t : ℝ) (w : Word (Fin n) (Expr Unit))
    (r s : Expr Unit) (g : Formula Unit) : Prop :=
  Realizes cs p ∧ IsAlgebraic ℚ t ∧ Generates p t ∧
  (∃ (v : ℝ) (a : Fin n → ℕ), Marked p v ∧ (∀ i, 0 < a i) ∧
      t = v + pool (sqTable p) a) ∧
  Proper p (w.eval t).coords ∧
  (∀ ρ, g.Holds ρ ↔ ρ () = t) ∧ (uniFormula cs w r s).Holds (fun _ => t)

theorem from_algebraic {p : Fin n → V} (h : Realizes cs p)
    (alg : ∀ i j, IsAlgebraic ℚ (sqTable p i j)) :
    ∃ t w r s g, FromPose cs p t w r s g := by
  obtain ⟨v,a,m,pos,ha,gen⟩ := optimal p h.1 alg
  let t := v + pool (sqTable p) a
  obtain ⟨b,hd,hh,hb,pr⟩ := (gen.least (adjoin ℚ {t})).mp le_rfl
  obtain ⟨w,r,s,e,er,es⟩ := word_expr ha hb
  obtain ⟨g,hg⟩ := Hinge.alg_exact (Expr.var ()) ha
  refine ⟨t,w,r,s,g,h,ha,gen,⟨v,a,m,pos,rfl⟩,?_,hg,?_⟩
  · rw [e]
    exact pr
  rw [uniFormula_iff,e,er,es]
  exact ⟨hd,hh,mul_inv_cancel₀ hd.ne',mul_inv_cancel₀ hh.ne',(transport_pose pr cs).mp h⟩

theorem one_parameter :
    (∃ p, Realizes cs p) ↔ ∃ p t w r s g, FromPose cs p t w r s g := by
  constructor
  · intro h
    obtain ⟨p,hp,alg⟩ := algebraic_solution cs h
    exact ⟨p,from_algebraic cs hp alg⟩
  rintro ⟨p,_,_,_,_,_,h⟩
  exact ⟨p,h.1⟩

theorem uni_complete :
    (∃ p, Realizes cs p) ↔ ∃ w r s, uni cs w r s = true := by
  constructor
  · intro h
    obtain ⟨_,t,w,r,s,_,_,_,_,_,_,_,ok⟩ := (one_parameter cs).mp h
    exact ⟨w,r,s,(uni_iff cs w r s).mpr ⟨t,(uniFormula_iff cs w r s t).mp ok⟩⟩
  rintro ⟨w,r,s,ok⟩
  obtain ⟨_,_,_,_,_,fit⟩ := (uni_iff cs w r s).mp ok
  exact ⟨_,fit⟩

assert_kernel_only word_expr
assert_kernel_only from_algebraic
assert_kernel_only one_parameter
assert_kernel_only uni_complete
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
