import TetraStereo.Combinatorics.UniversalMolSpatialNet
import TetraStereo.Combinatorics.UniversalMolSpatialParity
import TetraStereo.Combinatorics.UniversalMeterStereo

/-! # Metered route evaluation with a single parity label per body

The relative orientation is the difference of the two body labels.
The root label controls one common inversion. Every coordinate and
every closure test uses exactly the same values for the joints.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open Universal Universal.Work HexagonCage.Runtime HexagonStrip Five

def Ratio.mirror {J : Type} (s : Bool) (x : Ratio J) : Ratio J :=
  if s then ⟨0 - x.num,x.den⟩ else x

theorem Ratio.Gives.mirror {J : Type} {t : J → ℝ} {r : Ratio J} {a : ℝ}
    (h : Ratio.Gives t r a) (s : Bool) : Ratio.Gives t (r.mirror s) (if s then -a else a) := by
  cases s
  · exact h
  · exact ⟨h.1,by simp [Ratio.mirror,h.2]⟩

theorem Ratio.same {J : Type} {t : J → ℝ} {u v : Ratio J} {x y : ℝ}
    (a : Ratio.Gives t u x) (b : Ratio.Gives t v y) :
    (Ratio.test Formula.eq u v).Holds t ↔ x = y := by
  simp only [test,Formula.Holds,Expr.eval_mul,a.2,b.2,mul_assoc,
    mul_comm (v.den.eval t) (u.den.eval t)]
  exact mul_left_inj' (mul_pos a.1 b.1).ne'

namespace Net
variable {I B J : Type} (N : Net I B J)

def branch (s : B → Bool) (j : J) :=
  (N.port j).flip (s (N.link j).parent ^^ s (N.link j).child)

noncomputable def pose (s : B → Bool) (t : J → ℝ) : I → V :=
  if s N.root then -N.world (N.branch s) t else N.world (N.branch s) t

def Accept (cs : List (Constraint I)) (s : B → Bool) (t : J → ℝ) :=
  Bounded t ∧ N.Closed (N.branch s) t ∧ Realizes cs (N.pose s t)

theorem sound {cs : List (Constraint I)} {s : B → Bool} {t : J → ℝ} (h : N.Accept cs s t) :
    N.Fits (N.pose s t) ∧ Realizes cs (N.pose s t) := by
  refine ⟨?_,h.2.2⟩
  have ok := N.fits h.2.1
  unfold pose
  split
  · intro b i k hi hk
    rw [ok b i k hi hk,Pi.neg_apply,Pi.neg_apply,neg_sub_neg,norm_sub_rev]
  exact ok

def routeM (s : B → Bool) (x : Point) : List J → Meter (Hom J)
  | [] => unitOp (Hom.constant x)
  | j :: js => (routeM s x js).localOp ((N.port j).term (N.branch s j) (.var j))

theorem routeM_steps (s : B → Bool) (x : Point) (js : List J) :
    (N.routeM s x js).steps = js.length + 1 := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [routeM,Meter.localOp,List.length_cons,ih]

theorem routeM_out (ok : N.Well) (s : B → Bool) (t : J → ℝ) (x : Point) (js : List J) :
    Hom.Represents t (N.routeM s x js).out (N.along (N.branch s) t js (xyz x)) := by
  induction js with
  | nil => exact Hom.constant_out _ _
  | cons j js ih => exact (N.port j).term_out (ok.ready j) (N.branch s j) (.var j) ih

def getM (s : B → Bool) (i : Coord I) :=
  let b := N.owner i.1
  (N.routeM s (N.chart b i.1) (N.route b)).localOp fun v =>
    (v.coord i.2).mirror (s N.root)

theorem getM_out (ok : N.Well) (s : B → Bool) (t : J → ℝ) (i : Coord I) :
    Ratio.Gives t (N.getM s i).out (encode (N.pose s t) i) := by
  have e := ((N.routeM_out ok s t (N.chart (N.owner i.1) i.1) (N.route (N.owner i.1))).coord
    i.2).mirror (s N.root)
  simp only [pose,getM,Meter.localOp]
  cases eq : s N.root <;> rw [eq] at e <;> exact e

def matchM (s : B → Bool) (b : B) (i : I) :=
  let a := N.owner i
  ((N.routeM s (N.chart b i) (N.route b)).both
    (N.routeM s (N.chart a i) (N.route a)) Prod.mk).next fun z =>
    allListM (List.finRange 3) fun k =>
      unitOp (Ratio.test Formula.eq (z.1.coord k) (z.2.coord k))

theorem matchM_out (ok : N.Well) (s : B → Bool) (t : J → ℝ) (b : B) (i : I) :
    (N.matchM s b i).out.Holds t ↔ N.place (N.branch s) t b i = N.world (N.branch s) t i := by
  simp only [matchM,Meter.next,Meter.both,allListM,unitOp,Formula.holds_all,
    List.mem_finRange,true_implies]
  simp_rw [Ratio.same ((N.routeM_out ok s t _ _).coord _) ((N.routeM_out ok s t _ _).coord _)]
  exact ⟨fun h => by ext k; exact h k,fun h k => congrArg (fun v : V => v k) h⟩

theorem matchM_steps (s : B → Bool) (b : B) (i : I) :
    (N.matchM s b i).steps = (N.route b).length + (N.route (N.owner i)).length + 11 := by
  simp only [matchM,Meter.next,Meter.both,allListM,unitOp,routeM_steps,cells_const,
    List.length_finRange,loop]
  omega

assert_kernel_only sound
assert_kernel_only routeM_out
assert_kernel_only routeM_steps
assert_kernel_only getM_out
assert_kernel_only matchM_out
assert_kernel_only matchM_steps
end Net
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
