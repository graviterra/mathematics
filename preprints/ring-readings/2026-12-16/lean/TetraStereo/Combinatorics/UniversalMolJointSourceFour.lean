import TetraStereo.Combinatorics.UniversalMolJointSourceCount

/-!
# Joint range of the two squared diagonals of a strict unit four-cycle

These are the exact rows produced by the text compiler for S1SSS1 with
unit bond lengths, unrestricted nonbond distances and embedding guards.
No physical bond length or energy model is assigned to sulfur.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
open HexagonStrip HexagonCage Lens.Intake.Admit
open scoped InnerProductSpace

def rows : List (Constraint (Fin 4)) :=
  [.bond 0 1 (.exactly 1),.nonbond 0 2 {},.bond 0 3 (.exactly 1),
   .bond 1 2 (.exactly 1),.nonbond 1 3 {},.bond 2 3 (.exactly 1),
   .disjoint 0 1 2 3,.disjoint 0 3 1 2]

def plan : Plan := { byOrder := #[{},.exactly 1] }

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
theorem compiler : (prepareM plan true "S1SSS1").out = .ready rows := by
  apply check_ok
  decide +kernel

def Feasible (a b : ℝ) := 0 < a ∧ 0 < b ∧ a + b ≤ 4

private theorem gap (p : Fin 4 → V) :
    ‖p 0-p 2‖^2 + ‖p 1-p 3‖^2 + ‖(p 0-p 1)+(p 2-p 3)‖^2 =
      ‖p 0-p 1‖^2 + ‖p 0-p 3‖^2 + ‖p 1-p 2‖^2 + ‖p 2-p 3‖^2 := by
  rw [norm_add_sq_real]
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

theorem necessary {p : Fin 4 → V} (h : Realizes rows p) :
    Feasible (‖p 0-p 2‖^2) (‖p 1-p 3‖^2) := by
  have pos (i j : Fin 4) (ne : i ≠ j) : 0 < ‖p i-p j‖^2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h.1.ne ne)))
  have ok := h.2
  simp only [rows,List.forall_mem_cons,Constraint.Holds,Band.exactly_iff,Rat.cast_one] at ok
  obtain ⟨a,_,b,c,_,d,_⟩ := ok
  have e := gap p
  rw [a,b,c,d] at e
  exact ⟨pos _ _ (by decide),pos _ _ (by decide),
    by linarith only [e,sq_nonneg (‖(p 0-p 1)+(p 2-p 3)‖)]⟩

noncomputable def frame (x y z : ℝ) : Fin 4 → V :=
  ![!₂[x,0,z],!₂[0,y,0],!₂[-x,0,z],!₂[0,-y,0]]

private theorem clear {x y : ℝ} (z : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let p := frame x y z
    Separated (p 0) (p 1) (p 2) (p 3) ∧ Separated (p 0) (p 3) (p 1) (p 2) := by
  dsimp only
  constructor <;> intro s t _ _ h
  all_goals
    have e := congrArg (fun v : V => v 0) h
    have f := congrArg (fun v : V => v 1) h
    simp [frame,Matrix.cons_val_two,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] at e f
    linarith only [congrArg (fun r : ℝ => r*y) e,congrArg (fun r : ℝ => r*x) f,mul_pos hx hy]

theorem frame_fit {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (sphere : x^2 + y^2 + z^2 = 1) :
    let p := frame x y z
    Realizes rows p ∧ ‖p 0-p 2‖^2 = 4*x^2 ∧ ‖p 1-p 3‖^2 = 4*y^2 := by
  let p := frame x y z
  have e : ‖p 0-p 1‖ = 1 ∧ ‖p 0-p 3‖ = 1 ∧ ‖p 1-p 2‖ = 1 ∧ ‖p 2-p 3‖ = 1 ∧
      ‖p 0-p 2‖^2 = 4*x^2 ∧ ‖p 1-p 3‖^2 = 4*y^2 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals
      try apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      simp [p,frame,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,Matrix.cons_val_two]
      linarith only [sphere]
  obtain ⟨a,b,c,d,u,v⟩ := e
  have diff : p 0 ≠ p 1 ∧ p 0 ≠ p 3 ∧ p 1 ≠ p 2 ∧ p 2 ≠ p 3 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 3 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply sub_ne_zero.mp
      apply norm_ne_zero_iff.mp
      first | (rw [a]; norm_num) | (rw [b]; norm_num) | (rw [c]; norm_num) | (rw [d]; norm_num)
            | (intro h; rw [h] at u; nlinarith only [u,sq_pos_of_pos hx])
            | (intro h; rw [h] at v; nlinarith only [v,sq_pos_of_pos hy])
  obtain ⟨ab,ad,bc,cd,ac,bd⟩ := diff
  refine ⟨⟨?_,?_⟩,u,v⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; revert h; assumption)
            | (exfalso; apply Ne.symm _ h; assumption)
  have any (t : ℝ) : Band.contains {} t := ⟨trivial,trivial⟩
  have ok := clear z hx hy
  simp only [rows,List.forall_mem_cons,Constraint.Holds,Band.exactly_iff,Rat.cast_one]
  exact ⟨a,any _,b,c,any _,d,ok.1,ok.2,by simp⟩

theorem joint (a b : ℝ) :
    (∃ p, Realizes rows p ∧ ‖p 0-p 2‖^2 = a ∧ ‖p 1-p 3‖^2 = b) ↔ Feasible a b := by
  constructor
  · rintro ⟨p,h,rfl,rfl⟩
    exact necessary h
  rintro ⟨ha,hb,le⟩
  let x := Real.sqrt (a/4)
  let y := Real.sqrt (b/4)
  let z := Real.sqrt (1-a/4-b/4)
  have hx : x^2 = a/4 := Real.sq_sqrt (by positivity)
  have hy : y^2 = b/4 := Real.sq_sqrt (by positivity)
  have hz : z^2 = 1-a/4-b/4 := Real.sq_sqrt (by linarith only [le])
  obtain ⟨h,u,v⟩ := frame_fit (x := x) (y := y) (z := z)
    (by unfold x; positivity) (by unfold y; positivity) (by linarith only [hx,hy,hz])
  exact ⟨_,h,by linarith only [u,hx],by linarith only [v,hy]⟩

theorem runM_of_ready {d : Plan} {flag : Bool} {src : String} {n : ℕ}
    {cs : List (Constraint (Fin n))} (ok : (prepareM d flag src).out = .ready cs) :
    (runM d flag src).out = report (count cs) := by
  simp only [runM,Runtime.Meter.next,ok,finishM,Runtime.Meter.localOp,
    (Chord.accelerated_spec cs).1]

theorem infinite : (runM plan true "S1SSS1").out = .infinite := by
  have h : count rows = none := by
    apply (count_none_iff_interval _).mpr
    refine ⟨.inl (0,2),0,4,by norm_num,fun t ht => ?_⟩
    obtain ⟨p,fit,e,_⟩ := (joint t (4-t)).mpr ⟨ht.1,sub_pos.mpr ht.2,by linarith⟩
    exact ⟨p,fit,e.symm⟩
  exact (runM_of_ready compiler).trans (congrArg report h)

assert_kernel_only compiler
assert_kernel_only necessary
assert_kernel_only frame_fit
assert_kernel_only joint
assert_kernel_only runM_of_ready
assert_kernel_only infinite
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
