import TetraStereo.Combinatorics.UniversalMolJointRenameExamplesFree
import TetraStereo.Combinatorics.UniversalAtlasHeight

/-!
# A triangle fixed pointwise certifies freeness

The triangle can depend on both the realization and the two permutations.
If two reordered poses match by proper motion and agree on a noncollinear
triangle, then their coordinates agree at every site.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Division
open HexagonStrip HexagonCage Atlas.Height

variable {n : ℕ}

theorem anchored {p : Fin n → V} (inj : Function.Injective p)
    {g h : Fin n → Fin n} (surj : Function.Surjective g)
    (pr : Proper (p ∘ g) (p ∘ h))
    {a b c : Fin n} (fix : ∀ x ∈ [a,b,c], g x = h x)
    (pos : 0 < area (p ∘ g) a b c) : g = h := by
  funext i
  by_contra ne
  obtain ⟨j,ej⟩ := surj (h i)
  have ji : j ≠ i := fun e => ne (e ▸ ej)
  let f := Function.update g i (h i)
  have fi : f i = h i := by simp [f]
  have fj : f j = h i := by simp [f,ji,ej]
  have pinned (x : Fin n) (hx : x ∈ [a,b,c]) : f x = g x := by
    have xi : x ≠ i := fun e => ne (e ▸ fix x hx)
    simp [f,xi]
  have fit := (sameShape_iff a _ _).mpr pr
  have rows : Rows a b c (p ∘ g) (p ∘ f) := by
    intro x hx l
    simp only [table,Function.comp_apply,pinned x hx]
    by_cases li : l = i
    · subst l
      rw [fi,fix x hx]
      simpa only [Function.comp_apply,fix x hx] using fit.1 x i
    simp [f,li]
  have heights (l : Fin n) : vol (p ∘ g) a b c l = vol (p ∘ f) a b c l := by
    change vol p (g a) (g b) (g c) (g l) = vol p (f a) (f b) (f c) (f l)
    rw [pinned a (by simp),pinned b (by simp),pinned c (by simp)]
    by_cases li : l = i
    · subst l
      rw [fi]
      have same := fit.2 b c i
      change vol p (g a) (g b) (g c) (g i) = vol p (h a) (h b) (h c) (h i) at same
      simpa only [fix a (by simp),fix b (by simp),fix c (by simp)] using same
    simp [f,li]
  have d := rows.entry pos i j (by rw [heights,heights])
  have e : p (g i) = p (h i) := by
    simpa [table,fi,fj,ej,sq_eq_zero_iff,sub_eq_zero] using d
  exact ne (inj e)

variable {G : Scheme n} {cs : List (Constraint (Fin n))}

theorem free_of_anchors (triangles : ∀ p, Realizes cs p → ∀ g ∈ G.moves, ∀ h ∈ G.moves,
    g ≠ h → ∃ a b c, (∀ x ∈ [a,b,c], g x = h x) ∧ 0 < area (p ∘ g) a b c) :
    Free G cs := by
  intro p hp g hg h hh pr
  by_contra ne
  obtain ⟨_,_,_,fix,pos⟩ := triangles p hp g hg h hh ne
  exact ne (anchored hp.1 (G.bijective hg).2 pr fix pos)

theorem free_of_triangle (a b c : Fin n)
    (fixed : ∀ g ∈ G.moves, ∀ x ∈ [a,b,c], g x = x)
    (positive : ∀ p, Realizes cs p → 0 < area p a b c) : Free G cs := by
  apply free_of_anchors
  intro p hp g hg h hh _
  refine ⟨a,b,c,fun x hx => (fixed g hg x hx).trans (fixed h hh x hx).symm,?_⟩
  simpa only [area,Atlas.Height.gram,Function.comp_apply,fixed g hg a (by simp),fixed g hg b (by simp),
    fixed g hg c (by simp)] using positive p hp

assert_kernel_only anchored
assert_kernel_only free_of_anchors
assert_kernel_only free_of_triangle

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Division
