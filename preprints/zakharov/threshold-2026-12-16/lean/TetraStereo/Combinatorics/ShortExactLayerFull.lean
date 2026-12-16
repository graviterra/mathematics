import TetraStereo.Combinatorics.ShortExactLayerCubic

/-!
# Keeping three independent local readings in an arbitrary frame

The rows of the change-of-basis matrix express the common frame in
terms of three directions whose totals are in the prime field.
Preserving its determinant forces all three totals to be zero if
the projected totals vanish. This would defeat the local detector.
-/
namespace Zakharov.Transport.Trio
open Specialize.Triple Finset
variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

def Full (B : ι → Fin 2 → ZMod p) (X : ι → E K) (S : Finset ι) :=
  ∃ x y z, Frame x y z ∧ On B X S x ∧ On B X S y ∧ On B X S z

variable {U : Fin 3 → E K} {V : E K → Prop}

private theorem frame_det (f : Frame (U 0) (U 1) (U 2)) :
    (Matrix.of U).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.vecMul_surjective_iff_isUnit.mp
  intro v
  obtain ⟨r,s,t,e⟩ := f v
  refine ⟨![r,s,t],?_⟩
  funext j
  simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_three] using (congrFun e j).symm

theorem full_guard {x y z : E K} (fu : Frame (U 0) (U 1) (U 2)) (h : Seen p V)
    (f : Frame x y z) (hx : Reads p V x) (hy : Reads p V y) (hz : Reads p V z) :
    Cubic p U V := by
  choose r s t e using fun i => f (U i)
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i => ![r i,s i,t i]
  have nA : A.det ≠ 0 := by
    have eq : Matrix.of U = A * Matrix.of ![x,y,z] := by
      ext i j
      simpa [A,Matrix.mul_apply,Fin.sum_univ_three] using congrFun (e i) j
    have nz := frame_det fu
    rw [eq,Matrix.det_mul] at nz
    exact left_ne_zero_of_mul nz
  refine ⟨A,nA,fun φ hφ v hv bad => ?_⟩
  obtain ⟨a,ha⟩ := hx v hv
  obtain ⟨b,hb⟩ := hy v hv
  obtain ⟨c,hc⟩ := hz v hv
  have inj : Function.Injective (A.map φ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hφ))
  have eq : ![a,b,c] = (0 : E (ZMod p)) := by
    apply inj
    rw [Matrix.mulVec_zero]
    funext i
    have test_eq : test (U i) v = a • r i + b • s i + c • t i := by
      rw [e,combine3,ha,hb,hc,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,
        mul_comm (r i),mul_comm (s i),mul_comm (t i)]
    have hi := bad i
    rw [test_eq,map_add,map_add,map_smul,map_smul,map_smul] at hi
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three,A,mul_comm] using hi
  have za : a = 0 := congrFun eq 0
  have zb : b = 0 := congrFun eq 1
  have zc : c = 0 := congrFun eq 2
  obtain ⟨w,_,nw⟩ := h v hv
  obtain ⟨i,j,k,rfl⟩ := f w
  exact nw (by simp [combine3,ha,hb,hc,za,zb,zc])

theorem Full.cubic [DecidableEq ι] {B : ι → Fin 2 → ZMod p} {X : ι → E K}
    {S T : Finset ι} (hf : Full B X T) (sub : S ⊆ T)
    (h : Readout p (point B X)) (fu : Frame (U 0) (U 1) (U 2)) :
    Cubic p U (Sums B X S) := by
  obtain ⟨x,y,z,f,hx,hy,hz⟩ := hf
  exact full_guard fu (seen h S) f (hx.reads sub) (hy.reads sub) (hz.reads sub)

assert_kernel_only full_guard
assert_kernel_only Full.cubic
#print axioms Zakharov.Transport.Trio.Full.cubic
end Zakharov.Transport.Trio
