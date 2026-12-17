import TetraStereo.Combinatorics.UniversalAtlasSense
import TetraStereo.Combinatorics.UniversalMolJointReal

/-!
# Axial data recover one proper pose and every supported constraint

No genericity or injectivity hypothesis is needed for the motion.
The chosen axis need not be a bond. Centering at any point is allowed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
open HexagonStrip HexagonCage
open scoped InnerProductSpace

variable {I : Type}

variable {d : ℝ} {G H : I → I → ℝ} {a : I → ℝ} {u v : V} {p q : I → V}

theorem Reads.align (hd : 0 < d) (e : Reads d a G H u p) (f : Reads d a G H v q) :
    ∃ R : Shape.Motion, Shape.Direct R ∧ ∀ i, R (p i) = q i := by
  obtain ⟨ud,ua,ug,uh⟩ := e
  obtain ⟨vd,va,vg,vh⟩ := f
  apply Shape.rigid
  · intro i j
    have t := (ug i j).trans (vg i j).symm
    simp only [g,ud,vd,ua,va,sub_left_inj] at t
    exact mul_left_cancel₀ hd.ne' t
  intro i j k
  have s := volume u (p i) (p j) (p k)
  have t := volume v (q i) (q j) (q k)
  simp only [ud,ua,uh] at s
  simp only [vd,va,vh] at t
  exact mul_left_cancel₀ hd.ne' (s.trans t.symm)

theorem Reads.proper (o : V) (hd : 0 < d)
    (e : Reads d a G H u (fun i => p i-o)) (f : Reads d a G H v q) :
    Proper p q := by
  obtain ⟨R,h,t⟩ := Reads.align hd e f
  refine ⟨R,-R o,h,fun i => ?_⟩
  rw [← sub_eq_add_neg,← map_sub]
  exact t i

theorem transport_pose (eq : Proper p q) (cs : List (Constraint I)) :
    Realizes cs p ↔ Realizes cs q := by
  have inj : Function.Injective p ↔ Function.Injective q := by
    obtain ⟨R,b,_,e⟩ := eq
    simp only [Function.Injective,← e,add_left_inj,R.injective.eq_iff]
  have row (c : Constraint I) : c.Holds p ↔ c.Holds q := by
    by_cases hc : Atlas.IsMetric c
    · exact Atlas.nonhand hc (fun i _ j _ => ((sameShape_iff i p q).mpr eq).1 i j)
    cases c <;> simp only [Atlas.IsMetric] at hc <;> try contradiction
    all_goals
      rename_i o i j k s
      change s.accepts (volumeAt o p i j k) ↔ s.accepts (volumeAt o q i j k)
      rw [((sameShape_iff o p q).mpr eq).2 i j k]
  simp only [Realizes,inj,row]

theorem encode (p : I → V) (o u : V) (hu : u ≠ 0) :
    ∃ w : Word I ℝ, w.d = ‖u‖^2 ∧ 0 < w.h ∧
      (∀ i, w.a i = ⟪u,p i-o⟫_ℝ) ∧ Proper p w.coords := by
  let x := fun i => p i-o
  have hd := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
  obtain ⟨h,y,z,f⟩ := (coherent u x).factor hd
  refine ⟨⟨_,h,fun i => ⟪u,x i⟫_ℝ,y,z⟩,rfl,f.1,fun _ => rfl,?_⟩
  exact Reads.proper o hd (u := u) ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    (f.decode hd _)

assert_kernel_only Reads.align
assert_kernel_only Reads.proper
assert_kernel_only transport_pose
assert_kernel_only encode
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
