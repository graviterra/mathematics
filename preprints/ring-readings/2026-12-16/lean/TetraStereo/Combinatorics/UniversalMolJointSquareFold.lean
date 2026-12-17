import TetraStereo.Combinatorics.UniversalMolJointSquareFoldRigid

/-!
# A polynomial pair for the four-cycle up to all cycle symmetries

Unit edge equations alone suffice. The sum and product of the two
squared diagonals recover their unordered pair. A quarter turn can
exchange the diagonals and a reversal can independently change the
orientation. Classification extends through every limiting collision.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open HexagonStrip HexagonCage Rename Set

def SameDiagonals (p q : Map4) :=
  A p = A q ∧ B p = B q ∨ A p = B q ∧ B p = A q

theorem turn_diagonals (p : Map4) (f : Bool) (k : Site) :
    SameDiagonals (p ∘ turn f k) p := by
  have ra : ‖p 2-p 0‖^2 = A p := congrArg (fun t : ℝ => t^2) (norm_sub_rev (p 2) (p 0))
  have rb : ‖p 3-p 1‖^2 = B p := congrArg (fun t : ℝ => t^2) (norm_sub_rev (p 3) (p 1))
  unfold SameDiagonals
  cases f <;> fin_cases k <;>
    first | left; constructor <;> first | rfl | exact ra | exact rb
          | right; constructor <;> first | rfl | exact ra | exact rb

variable {p q : Map4}

theorem ring_diagonals (h : Related ringGroup p q) : SameDiagonals p q := by
  obtain ⟨g,hg,pr⟩ := h
  obtain ⟨f,k,rfl⟩ := (mem_cycles _).mp hg
  have m := ((sameShape_iff 0 _ _).mpr pr).1
  unfold SameDiagonals
  rw [show A p = A (q ∘ turn f k) from m 0 2,show B p = B (q ∘ turn f k) from m 1 3]
  exact turn_diagonals _ _ _

theorem mirror_ring (h : Related mirror p q) : Related ringGroup p q := by
  obtain ⟨g,hg,m⟩ := h
  exact ⟨g,mirror_sub hg,m⟩

theorem ring_diagonals_iff (hp : UnitEdges p) (hq : UnitEdges q) :
    Related ringGroup p q ↔ SameDiagonals p q := by
  refine ⟨ring_diagonals,?_⟩
  rintro (h|⟨a,b⟩)
  · exact mirror_ring ((mirror_iff hp hq).mpr h)
  have m : Related mirror p (q ∘ quarter) :=
    (mirror_iff hp hq.rotate).mpr ⟨a,b.trans (quarter_readings q).2.symm⟩
  exact (mirror_ring m).trans
    ⟨quarter,(mem_cycles _).mpr ⟨false,1,rfl⟩,(values_iff _ _).mp rfl⟩

noncomputable def polynomial (p : Map4) := (A p+B p,A p*B p)

theorem roots : polynomial p = polynomial q ↔ SameDiagonals p q := by
  simp only [polynomial,Prod.mk.injEq,SameDiagonals]
  constructor
  · rintro ⟨s,r⟩
    have e : (A p-A q)*(A p-B q) = 0 := by linear_combination A p * s - r
    rcases mul_eq_zero.mp e with h|h
    · exact .inl ⟨sub_eq_zero.mp h,by linarith only [s,h]⟩
    exact .inr ⟨sub_eq_zero.mp h,by linarith only [s,h]⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · rw [a,b]
    exact ⟨rfl,rfl⟩
  rw [a,b,add_comm,mul_comm]
  exact ⟨rfl,rfl⟩

theorem polynomial_continuous : Continuous polynomial := by
  unfold polynomial A B
  fun_prop

theorem polynomial_iff (hp : UnitEdges p) (hq : UnitEdges q) :
    polynomial p = polynomial q ↔ Related ringGroup p q :=
  roots.trans (ring_diagonals_iff hp hq).symm

theorem polynomial_exact :
    Continuous polynomial ∧ ∀ p ∈ closure (Realizes rows), ∀ q ∈ closure (Realizes rows),
      (polynomial p = polynomial q ↔ Related ringGroup p q) :=
  ⟨polynomial_continuous,fun _ hp _ hq => polynomial_iff (closure_edges hp) (closure_edges hq)⟩

noncomputable def major (p : Map4) := max (A p) (B p)
noncomputable def minor (p : Map4) := min (A p) (B p)

theorem sorted (p : Map4) :
    (major p + minor p,major p * minor p) = polynomial p := by
  unfold major minor polynomial
  rcases le_total (A p) (B p) with h|h
  · rw [max_eq_right h,min_eq_left h,add_comm,mul_comm]
  rw [max_eq_left h,min_eq_right h]

theorem sorted_of_related (h : Related ringGroup p q) :
    major p = major q ∧ minor p = minor q := by
  unfold major minor
  rcases ring_diagonals h with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
    exact ⟨rfl,rfl⟩
  rw [a,b,max_comm,min_comm]
  exact ⟨rfl,rfl⟩

theorem sorted_iff (hp : UnitEdges p) (hq : UnitEdges q) :
    Related ringGroup p q ↔ major p = major q ∧ minor p = minor q := by
  refine ⟨sorted_of_related,?_⟩
  rintro ⟨a,b⟩
  rw [← polynomial_iff hp hq,← sorted,← sorted q,a,b]

theorem sorted_range (a b : ℝ) :
    (∃ p, Realizes rows p ∧ major p = a ∧ minor p = b) ↔
      0 < b ∧ b ≤ a ∧ a + b ≤ 4 := by
  constructor
  · rintro ⟨p,h,rfl,rfl⟩
    have u : Feasible (A p) (B p) := necessary h
    unfold minor major
    rw [max_add_min]
    exact ⟨lt_min u.1 u.2.1,min_le_max,u.2.2⟩
  rintro ⟨hb,le,s⟩
  obtain ⟨p,h,x,y⟩ := (joint a b).mpr ⟨hb.trans_le le,hb,s⟩
  refine ⟨p,h,?_⟩
  change A p = a at x
  change B p = b at y
  rw [major,minor,x,y]
  exact ⟨max_eq_left le,min_eq_right le⟩

assert_kernel_only ring_diagonals_iff
assert_kernel_only polynomial_iff
assert_kernel_only polynomial_exact
assert_kernel_only sorted_iff
assert_kernel_only sorted_range

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
