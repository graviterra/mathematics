import TetraStereo.Combinatorics.UniversalMolJointSquareFoldGroup
import TetraStereo.Combinatorics.UniversalMolJointSourceStrip

/-!
# Ordered diagonals classify a four-cycle with one allowed swap

These lemmas retain their force at collapsed diagonals. No injectivity
or separation condition enters the classification. Only the four unit
edge equations are used.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open HexagonStrip HexagonCage Rename Set

def UnitEdges (p : Map4) :=
  ‖p 0-p 1‖ = 1 ∧ ‖p 0-p 3‖ = 1 ∧ ‖p 1-p 2‖ = 1 ∧ ‖p 2-p 3‖ = 1

variable {p q : Map4}

theorem edges (h : Realizes rows p) : UnitEdges p := by
  have ok := h.2
  simp only [rows,List.forall_mem_cons,Constraint.Holds,Band.exactly_iff,Rat.cast_one] at ok
  obtain ⟨u,_,v,w,_,x,_⟩ := ok
  exact ⟨u,v,w,x⟩

theorem closed_edges : IsClosed {p | UnitEdges p} := by
  unfold UnitEdges
  simp only [setOf_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_eq <;> fun_prop

theorem closure_edges : closure (Realizes rows) ⊆ {p | UnitEdges p} :=
  closure_minimal (fun _ h => edges h) closed_edges

theorem UnitEdges.swap (hp : UnitEdges p) : UnitEdges (p ∘ swap13) :=
  ⟨hp.2.1,hp.1,(norm_sub_rev (p 3) (p 2)).trans hp.2.2.2,
    (norm_sub_rev (p 2) (p 1)).trans hp.2.2.1⟩

theorem UnitEdges.rotate (hp : UnitEdges p) : UnitEdges (p ∘ quarter) :=
  ⟨hp.2.2.1,(norm_sub_rev (p 1) (p 0)).trans hp.1,hp.2.2.2,
    (norm_sub_rev (p 3) (p 0)).trans hp.2.1⟩

theorem UnitEdges.metric (hp : UnitEdges p) (hq : UnitEdges q)
    (a : A p = A q) (b : B p = B q) :
    ∀ i j, ‖p i-p j‖^2 = ‖q i-q j‖^2 := by
  obtain ⟨x,y,z,w⟩ := hp
  obtain ⟨x',y',z',w'⟩ := hq
  have e01 := congrArg (fun t : ℝ => t^2) (x.trans x'.symm)
  have e03 := congrArg (fun t : ℝ => t^2) (y.trans y'.symm)
  have e12 := congrArg (fun t : ℝ => t^2) (z.trans z'.symm)
  have e23 := congrArg (fun t : ℝ => t^2) (w.trans w'.symm)
  unfold A at a
  unfold B at b
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | assumption | (rw [sub_self,sub_self]) | (rw [norm_sub_rev,norm_sub_rev (q _)]; assumption)

private theorem all_volumes (v : vol p = vol q) (i j k : Site) :
    volumeAt 0 p i j k = volumeAt 0 q i j k := by
  have xx (a b : V) : det a a b = 0 := by unfold det; ring
  have yy (a b : V) : det a b b = 0 := by unfold det; ring
  have zz (a b : V) : det a b a = 0 := by unfold det; ring
  have x (a b : V) : det 0 a b = 0 := by simp [det]
  have y (a b : V) : det a 0 b = 0 := by simp [det]
  have z (a b : V) : det a b 0 = 0 := by simp [det]
  unfold vol volumeAt at v
  unfold det at v
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [volumeAt,xx,yy,zz,x,y,z]
  all_goals unfold det; linarith only [v]

theorem UnitEdges.proper (hp : UnitEdges p) (hq : UnitEdges q)
    (a : A p = A q) (b : B p = B q) (v : vol p = vol q) : Proper p q :=
  (sameShape_iff 0 _ _).mp ⟨hp.metric hq a b,all_volumes v⟩

theorem swap_readings (p : Map4) :
    A (p ∘ swap13) = A p ∧ B (p ∘ swap13) = B p ∧ vol (p ∘ swap13) = -vol p := by
  refine ⟨rfl,congrArg (fun t : ℝ => t^2) (norm_sub_rev (p 3) (p 1)),?_⟩
  change det (p 3-p 0) (p 2-p 0) (p 1-p 0) = -det (p 1-p 0) (p 2-p 0) (p 3-p 0)
  unfold det
  ring

theorem quarter_readings (p : Map4) : A (p ∘ quarter) = B p ∧ B (p ∘ quarter) = A p :=
  ⟨rfl,congrArg (fun t : ℝ => t^2) (norm_sub_rev (p 2) (p 0))⟩

theorem mirror_iff (hp : UnitEdges p) (hq : UnitEdges q) :
    Related mirror p q ↔ A p = A q ∧ B p = B q := by
  constructor
  · rintro ⟨g,hg,pr⟩
    have m := ((sameShape_iff 0 _ _).mpr pr).1
    change g ∈ [id,swap13] at hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact ⟨m 0 2,m 1 3⟩
    exact ⟨m 0 2,(m 1 3).trans (swap_readings q).2.1⟩
  rintro ⟨a,b⟩
  have m := hp.metric hq a b
  have sqs : vol p ^ 2 = vol q ^ 2 := by
    rw [sq,sq]
    exact Atlas.volume_product m 0 1 2 3 0 1 2 3
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqs with v|v
  · exact of_proper _ ((sameShape_iff 0 _ _).mp ⟨m,all_volumes v⟩)
  obtain ⟨_,be,ve⟩ := swap_readings q
  exact ⟨swap13,by simp [mirror],(sameShape_iff 0 _ _).mp
    ⟨hp.metric hq.swap a (b.trans be.symm),all_volumes (v.trans ve.symm)⟩⟩

noncomputable def diagonals (p : Map4) := (A p,B p)

theorem diagonals_exact :
    Continuous diagonals ∧ ∀ p ∈ closure (Realizes rows), ∀ q ∈ closure (Realizes rows),
      (diagonals p = diagonals q ↔ Related mirror p q) := by
  constructor
  · unfold diagonals A B
    fun_prop
  intro p hp q hq
  rw [mirror_iff (closure_edges hp) (closure_edges hq),diagonals,diagonals,Prod.mk.injEq]

assert_kernel_only UnitEdges.proper
assert_kernel_only closure_edges
assert_kernel_only swap_readings
assert_kernel_only quarter_readings
assert_kernel_only mirror_iff
assert_kernel_only diagonals_exact

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
