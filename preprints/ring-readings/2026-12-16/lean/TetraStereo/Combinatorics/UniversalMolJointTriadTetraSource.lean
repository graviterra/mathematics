import TetraStereo.Combinatorics.UniversalMolJointSourceFour
import TetraStereo.Combinatorics.UniversalMolJointSourceReplay

/-!
# The labelled unit tetrahedron from the ring parser

The atom order is retained. The two classes count labelled placements
under proper motion. Permuting identical atoms is a separate operation.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Triad.Tetra
open HexagonStrip HexagonCage Line.Pose Line.Pose.Source
open scoped InnerProductSpace

def rows : List (Constraint (Fin 4)) :=
  [.bond 0 1 (.exactly 1),.bond 0 2 (.exactly 1),.bond 0 3 (.exactly 1),
   .bond 1 2 (.exactly 1),.bond 1 3 (.exactly 1),.bond 2 3 (.exactly 1),
   .disjoint 0 1 2 3,.disjoint 0 2 1 3,.disjoint 0 3 1 2]

private def check : Stage → Bool
  | .ready (n := n) cs => if e : n = 4 then decide ((e ▸ cs) = rows) else false
  | _ => false

private theorem check_ok (s : Stage) (ok : check s = true) : s = .ready rows := by
  cases s with
  | @ready n cs =>
    by_cases e : n = 4
    · subst n
      simp [check] at ok
      rw [ok]
    simp [check,e] at ok
  | _ => contradiction

set_option maxHeartbeats 1500000 in
theorem compiler : (prepareM Replay.unitBonds true "P12P3P1P23").out = .ready rows := by
  apply check_ok
  decide +kernel

theorem two : count rows = some 2 := by
  have h := (Four.runM_of_ready compiler).symm.trans Replay.cage_count
  cases eq : count rows with
  | none => rw [eq] at h; contradiction
  | some k => rw [eq] at h; exact congrArg some (Answer.finite.inj h)

variable {p q : Fin 4 → V}

theorem metric (h : Realizes rows p) (i j : Fin 4) (ne : i ≠ j) : ‖p i-p j‖ = 1 := by
  have ok := h.2
  simp only [rows,List.forall_mem_cons,Constraint.Holds,Band.exactly_iff,Rat.cast_one] at ok
  obtain ⟨a,b,c,d,e,f,_⟩ := ok
  fin_cases i <;> fin_cases j <;>
    first | exact (ne rfl).elim | assumption | (rw [norm_sub_rev]; assumption)

theorem gram (h : Realizes rows p) (i j : Fin 4) :
    ⟪p i-p 0,p j-p 0⟫_ℝ = if i = 0 ∨ j = 0 then 0 else if i = j then 1 else 1/2 := by
  by_cases a : i = 0
  · simp [a]
  by_cases b : j = 0
  · simp [b]
  by_cases c : i = j
  · subst j
    simp [a,metric h i 0 a]
  have e := norm_sub_sq_real (p i-p 0) (p j-p 0)
  rw [sub_sub_sub_cancel_right,metric h i j c,metric h i 0 a,metric h j 0 b] at e
  simp only [a,b,c,or_self,if_false]
  linarith only [e]

noncomputable def orient (p : Fin 4 → V) := volumeAt 0 p 1 2 3

theorem square (h : Realizes rows p) : orient p ^ 2 = 1/2 := by
  rw [orient,volumeAt,sq,HexagonOrbit.mixed_gram]
  simp +decide only [gram h]
  norm_num

theorem proper (h : Realizes rows p) (g : Realizes rows q) :
    Proper p q ↔ orient p = orient q := by
  rw [← sameShape_iff 0]
  refine ⟨fun a => a.2 1 2 3,fun eq => ⟨?_,?_⟩⟩
  · intro i j
    by_cases e : i = j
    · simp [e]
    rw [metric h i j e,metric g i j e]
  intro i j k
  have nz : orient p ≠ 0 := by
    intro z
    have u := square h
    rw [z] at u
    norm_num at u
  apply mul_left_cancel₀ nz
  conv_rhs => rw [eq]
  simp only [orient,volumeAt,HexagonOrbit.mixed_gram,gram h,gram g]

theorem both :
    ∃ p q, Realizes rows p ∧ Realizes rows q ∧
      orient p = Real.sqrt 2 / 2 ∧ orient q = -(Real.sqrt 2 / 2) := by
  obtain ⟨r,h,sep,_⟩ := (count_exact rows 2).mp two
  have ne : orient (r 0) ≠ orient (r 1) :=
    fun e => (by decide : (0:Fin 2) ≠ 1) (sep 0 1 ((proper (h 0) (h 1)).mpr e))
  have eq (i) : orient (r i) ^ 2 = (Real.sqrt 2 / 2)^2 := by
    rw [square (h i),div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eq 0) with a|a <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eq 1) with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact ⟨_,_,h 0,h 1,a,b⟩
  · exact ⟨_,_,h 1,h 0,b,a⟩
  exact (ne (a.trans b.symm)).elim

assert_kernel_only compiler
assert_kernel_only two
assert_kernel_only metric
assert_kernel_only gram
assert_kernel_only square
assert_kernel_only proper
assert_kernel_only both
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Triad.Tetra
