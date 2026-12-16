import TetraStereo.Combinatorics.UniversalPoseRelaxRead

/-! # A feasible boundary point on a connected set

Intersect a connected set with finitely many closed halfspaces.
If some point passes and another fails, a feasible point lies on a
plane whose inequality can actually fail on the set. In particular a
plane containing the entire set cannot be the only reported boundary.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

structure Face where
  a : V
  h : ℝ

def Face.Pass (r : Face) (x : V) := r.h ≤ ⟪r.a,x⟫_ℝ
def Pass (L : List Face) (x : V) := ∀ r ∈ L, r.Pass x
def Feasible (L : List Face) (x : V) := ‖x‖^2 = 1 ∧ Pass L x
def Cuts (S : Set V) (r : Face) := ∃ x ∈ S, ¬r.Pass x

def exposed (S : Set V) (L : List Face) : Set V :=
  {x | ∃ r ∈ L, Cuts S r ∧ ⟪r.a,x⟫_ℝ ≤ r.h}

theorem closed_pass (L : List Face) : IsClosed {x | Pass L x} := by
  induction L with
  | nil => simp [Pass]
  | cons r L ih =>
    have c : IsClosed {x | r.Pass x} := isClosed_le continuous_const (by fun_prop)
    simpa [Pass,Set.setOf_and] using c.inter ih

theorem closed_exposed (S : Set V) (L : List Face) : IsClosed (exposed S L) := by
  induction L with
  | nil => simp [exposed]
  | cons r L ih =>
    by_cases g : Cuts S r
    · have c : IsClosed {x : V | ⟪r.a,x⟫_ℝ ≤ r.h} := isClosed_le (by fun_prop) continuous_const
      simpa [exposed,g,Set.setOf_or] using c.union ih
    simpa [exposed,g] using ih

theorem boundary (S : Set V) (conn : IsPreconnected S) (L : List Face)
    (yes : ∃ x ∈ S, Pass L x) (no : ∃ y ∈ S, ¬Pass L y) :
    ∃ x ∈ S, Pass L x ∧ ∃ r ∈ L, Cuts S r ∧ ⟪r.a,x⟫_ℝ = r.h := by
  have weak (y : V) (hy : y ∈ S) (e : ¬Pass L y) : y ∈ exposed S L := by
    unfold Pass at e
    push Not at e
    obtain ⟨r,hr,n⟩ := e
    exact ⟨r,hr,⟨y,hy,n⟩,le_of_not_ge n⟩
  have cover : S ⊆ {x | Pass L x} ∪ exposed S L := by
    intro y hy
    exact or_iff_not_imp_left.mpr (weak y hy)
  obtain ⟨y,hy,k⟩ := no
  obtain ⟨x,hx,ok,r,hr,w,f⟩ := isPreconnected_closed_iff.mp conn _ _
    (closed_pass L) (closed_exposed S L) cover yes ⟨y,hy,weak y hy k⟩
  exact ⟨x,hx,ok,r,hr,w,le_antisymm f (ok r hr)⟩

theorem cuts_nonzero {S : Set V} {r : Face} {x : V}
    (c : Cuts S r) (pass : r.Pass x) : r.a ≠ 0 := by
  obtain ⟨y,_,n⟩ := c
  intro e
  simp only [Face.Pass,e,inner_zero_left] at pass n
  exact n pass

theorem cuts_independent {a : V} {h : ℝ} (ha : a ≠ 0) {r : Face} {x : V}
    (c : Cuts {m : V | ‖m‖^2 = 1 ∧ ⟪a,m⟫_ℝ = h} r) (eq : ⟪a,x⟫_ℝ = h)
    (pass : r.Pass x) : cp a r.a ≠ 0 := by
  obtain ⟨y,⟨_,hy⟩,n⟩ := c
  intro k
  obtain ⟨v,f⟩ := Hinge.parallel_of_normal_zero ha k
  simp only [Face.Pass,f,real_inner_smul_left,eq,hy] at pass n
  exact n pass

assert_kernel_only boundary
assert_kernel_only cuts_nonzero
assert_kernel_only cuts_independent
end
end TetraStereo.Combinatorics.Universal.Patch
