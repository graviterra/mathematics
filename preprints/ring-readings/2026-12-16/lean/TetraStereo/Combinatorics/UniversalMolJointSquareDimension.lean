import TetraStereo.Combinatorics.UniversalMolJointSquareObstruction
import TetraStereo.Combinatorics.UniversalMolJointSquarePose
import TetraStereo.Combinatorics.UniversalMolJointSourceSingular

/-!
# Two continuous readings on strict poses, three if they extend to collisions

The lower bound applies to every pair of continuous readings extending
to the closure, even when invariance is imposed only on valid poses.
The upper bound is the two squared diagonal lengths and a signed volume.
On the open domain a bounded second channel suffices next to A−B.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
open Set
open HexagonStrip HexagonCage

def Classifies {X : Type} (f : Map4 → X) : Prop :=
  ∀ p q, Realizes rows p → Realizes rows q → (f p = f q ↔ Proper p q)

theorem no_single (f : Map4 → ℝ) (c : ContinuousOn f (Realizes rows)) : ¬ Classifies f := by
  intro ok
  have b : Bounds f 0 := by
    intro p q a d eq
    have m := ((sameShape_iff 0 p q).mpr ((ok _ _ a d).mp eq)).1
    simp only [A,B,m,sub_self,abs_zero,le_refl,and_self]
  exact (by norm_num : ¬ (2:ℝ) ≤ 0) (lower c b)

noncomputable def pair (p : Map4) : ℝ × ℝ := (A p - B p,clipped p)

theorem pair_exact : ContinuousOn pair (Realizes rows) ∧ Classifies pair := by
  constructor
  · exact code_continuous.fst.prodMk clipped_continuous
  intro p q a b
  refine ⟨fun e => clipped_exact p q a b (congrArg Prod.fst e) (congrArg Prod.snd e),?_⟩
  intro h
  have e := (code_iff a b).mpr h
  have first : (code p).1 = (code q).1 := congrArg Prod.fst e
  exact Prod.ext first (by change clipped p = clipped q; unfold clipped; rw [e])

theorem no_plane (f : Map4 → ℂ) (c : ContinuousOn f (closure (Realizes rows))) :
    ¬ Classifies f := by
  intro h
  exact impossible_on_closure Square.obstruction f c (fun p q a b => (h p q a b).mpr)
    (fun p q a b => (h p q a b).mp)

theorem no_pair (f : Map4 → ℝ × ℝ) (c : ContinuousOn f (closure (Realizes rows))) :
    ¬ Classifies f := by
  intro h
  apply no_plane (Complex.equivRealProdCLM.symm ∘ f)
    (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn c)
  intro p q a b
  exact Complex.equivRealProdCLM.symm.injective.eq_iff.trans (h p q a b)

noncomputable def triple (p : Map4) := (A p,B p,vol p)

theorem triple_exact : Continuous triple ∧ Classifies triple := by
  constructor
  · unfold triple A B vol volumeAt det
    fun_prop
  intro p q a b
  simp only [triple,Prod.mk.injEq]
  refine ⟨fun e => proper a b e.1 e.2.1 e.2.2,?_⟩
  intro h
  obtain ⟨m,v⟩ := (sameShape_iff 0 p q).mpr h
  exact ⟨m 0 2,m 1 3,v 1 2 3⟩

assert_kernel_only no_single
assert_kernel_only pair_exact
assert_kernel_only no_plane
assert_kernel_only no_pair
assert_kernel_only triple_exact

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
