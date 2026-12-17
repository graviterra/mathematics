import TetraStereo.Combinatorics.UniversalMolJointPose
import TetraStereo.Combinatorics.UniversalMolJointFrame
import TetraStereo.Combinatorics.UniversalMolDistanceLocalGram

/-!
# Polynomial axial charts from the scalar of a labelled pose

Fix two distinct labels. Polarize decoded squared separations to recover
the axial inner products and the transverse Gram form. Any positive
diagonal selects one row of that form and the corresponding oriented
volumes. When the whole transverse form vanishes, the axial readings
alone suffice. No Cartesian starting coordinates are used by the chart.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal HexagonStrip HexagonCage Axis
open scoped InnerProductSpace

variable {n : ℕ} (cs : List (Constraint (Fin n)))

def separation (i j : Fin n) : Scalar :=
  (packet cs).decode (.inl (i,j))

def axial (o r i : Fin n) : Scalar :=
  polarExpr (separation cs) (r,o) (i,o)

def transverse (o r i j : Fin n) : Scalar :=
  separation cs r o * axial cs o i j - axial cs o r i * axial cs o r j

def diagonal (o r i : Fin n) : Scalar := transverse cs o r i i

def patch (o r : Fin n) (j : Option (Fin n)) : Word (Fin n) Scalar :=
  match j with
  | some b => ⟨separation cs r o,diagonal cs o r b,axial cs o r,transverse cs o r b,
      fun i => (packet cs).decode (.inr ((o,r),b,i))⟩
  | none => ⟨separation cs r o,1,axial cs o r,fun _ => 0,fun _ => 0⟩

section
variable (finite : FinitePoses cs) {p : Fin n → V} (fit : Realizes cs p)
include finite fit

theorem separation_eval (i j : Fin n) :
    (separation cs i j).eval (fun _ => probe cs p) = ‖p i - p j‖ ^ 2 :=
  recover cs finite fit (.inl (i,j))

theorem axial_eval (o r i : Fin n) :
    (axial cs o r i).eval (fun _ => probe cs p) = ⟪p r-p o,p i-p o⟫_ℝ :=
  eval_polar (separation_eval cs finite fit) (r,o) (i,o)

theorem transverse_eval (o r i j : Fin n) :
    (transverse cs o r i j).eval (fun _ => probe cs p) =
      g (p r-p o) (p i-p o) (p j-p o) := by
  simp only [transverse,Expr.eval_sub,Expr.eval_mul,separation_eval cs finite fit,
    axial_eval cs finite fit,g]

theorem diagonal_nonneg (o r i : Fin n) :
    0 ≤ (diagonal cs o r i).eval (fun _ => probe cs p) := by
  rw [diagonal,transverse_eval cs finite fit]
  exact g_diag _ _

theorem patch_spec {o r : Fin n} (ne : r ≠ o) {j : Option (Fin n)}
    (ok : match j with
      | some i => 0 < (diagonal cs o r i).eval (fun _ => probe cs p)
      | none => ∀ i, (diagonal cs o r i).eval (fun _ => probe cs p) = 0) :
    let w := (patch cs o r j).eval (probe cs p)
    0 < w.d ∧ 0 < w.h ∧ Proper p w.coords := by
  let x i := p i-p o
  let d := ‖x r‖^2
  let a i := ⟪x r,x i⟫_ℝ
  let G i j := g (x r) (x i) (x j)
  let H i j := det (x r) (x i) (x j)
  have hd : 0 < d := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (fun e => ne (fit.1 e))))
  have coh : Coherent d G H := coherent (x r) x
  have e : Reads d a G H (x r) x := ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  cases j with
  | some b =>
    have hb : 0 < G b b := by
      simpa only [diagonal,transverse_eval cs finite fit] using ok
    simp only [patch,Word.eval,diagonal,separation_eval cs finite fit,axial_eval cs finite fit,
      transverse_eval cs finite fit,recover cs finite fit]
    exact ⟨hd,hb,Reads.proper (p o) hd e ((coh.row b hb).decode hd a)⟩
  | none =>
    have flat : ∀ i, G i i = 0 := by
      simpa only [diagonal,transverse_eval cs finite fit] using ok
    have f : Factor d G H 1 (fun _ => 0) (fun _ => 0) := by
      refine ⟨one_pos,fun i j => ?_⟩
      simpa using coh.flat hd i j (flat i)
    simp only [patch,Word.eval,separation_eval cs finite fit,axial_eval cs finite fit,
      Expr.eval_ofNat,Nat.cast_one,Nat.cast_zero]
    exact ⟨hd,one_pos,Reads.proper (p o) hd e (f.decode hd a)⟩
end

theorem blank_spec {p : Fin n → V} (same : ∀ i j, p i = p j) (t : ℝ) :
    Proper p ((frameBlank (I := Fin n)).eval t).coords := by
  cases isEmpty_or_nonempty (Fin n)
  · exact ⟨LinearIsometryEquiv.refl ℝ V,0,fun _ _ _ => rfl,fun i => isEmptyElim i⟩
  obtain ⟨o⟩ := ‹Nonempty (Fin n)›
  apply (sameShape_iff o _ _).mp
  constructor
  · intro i j
    rw [same i j]
    simp only [frameBlank,Word.eval,Word.coords,sub_self]
  intro i j k
  rw [volumeAt,volumeAt,same i o,same j o,same k o]
  simp only [frameBlank,Word.eval,Word.coords,sub_self]

assert_kernel_only separation_eval
assert_kernel_only axial_eval
assert_kernel_only transverse_eval
assert_kernel_only diagonal_nonneg
assert_kernel_only patch_spec
assert_kernel_only blank_spec

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
