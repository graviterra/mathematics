import TetraStereo.Combinatorics.UniversalMolJointSourceReplayCyclo

/-!
# Eight labelled classes and one geometry with exchangeable hydrogens

A closed circle of three labelled carbons carries three independently
exchangeable pairs. The proof validates every relabelling on the actual
compiled rows, including disjointness. One explicit pose and the unique
matching theorem suffice to count all labelled poses without following
the shortcut's distance search tree.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Replay.Cyclo
open HexagonStrip HexagonCage Twins

abbrev Bits := Bool × Bool × Bool

def flip (b : Bits) : Fin 9 → Fin 9 :=
  ![0,1,2,if b.1 then 4 else 3,if b.1 then 3 else 4,
    if b.2.1 then 6 else 5,if b.2.1 then 5 else 6,
    if b.2.2 then 8 else 7,if b.2.2 then 7 else 8]

theorem flip_ok (b : Bits) : Allowed sibling (flip b) := by
  revert b
  unfold Allowed
  decide +kernel

theorem flip_invol (b : Bits) : Function.Involutive (flip b) := by
  revert b
  unfold Function.Involutive
  decide +kernel

theorem flip_injective : Function.Injective flip := by
  intro x y e
  have read : ∀ b : Bits,
      (decide (flip b 3 = 4),decide (flip b 5 = 6),decide (flip b 7 = 8)) = b := by
    decide +kernel
  calc
    x = _ := (read x).symm
    _ = y := by rw [e,read]

theorem flip_complete {f : Fin 9 → Fin 9} (ok : Allowed sibling f)
    (inj : Function.Injective f) : ∃ b, f = flip b := by
  have pair (i j : Fin 9) (ij : i ≠ j) (a : sibling i = j) (b : sibling j = i) :
      f i = (if decide (f i = j) then j else i) ∧
      f j = (if decide (f i = j) then i else j) := by
    have s := ok i
    have t := ok j
    rw [a] at s
    rw [b] at t
    rcases s with si|si <;> rcases t with tj|tj <;> simp [si,tj,ij] <;>
      exact (ij (inj (si.trans tj.symm))).elim
  have anchor (i : Fin 9) (hi : sibling i = i) : f i = i :=
    (ok i).elim id (fun e => e.trans hi)
  have d := pair 3 4 (by decide) rfl rfl
  have e := pair 5 6 (by decide) rfl rfl
  have g := pair 7 8 (by decide) rfl rfl
  refine ⟨(decide (f 3 = 4),decide (f 5 = 6),decide (f 7 = 8)),?_⟩
  funext i
  fin_cases i
  · exact anchor 0 rfl
  · exact anchor 1 rfl
  · exact anchor 2 rfl
  · exact d.1
  · exact d.2
  · exact e.1
  · exact e.2
  · exact g.1
  · exact g.2

private def metric : Constraint (Fin 9) → Bool
  | .hand _ _ _ _ _ => false
  | _ => true

private theorem metric_rows (c : Constraint (Fin 9)) (hc : c ∈ cs) : Atlas.IsMetric c := by
  have ok : cs.all metric = true := by decide +kernel
  have good := List.all_eq_true.mp ok c hc
  cases c <;> simp [metric,Atlas.IsMetric] at good ⊢

def swapped (b : Bits) (i j : Fin 9) := D (flip b i) (flip b j)

set_option maxHeartbeats 1800000 in
theorem tables (b : Bits) : Atlas.Global (Atlas.liftQ (swapped b)) cs := by
  refine (Atlas.denseM_iff 0 (swapped b) cs).mp ?_
  rcases b with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem preserves {p : Fin 9 → V} (hp : Realizes cs p)
    (hd : ∀ i j, ‖p i - p j‖^2 = Atlas.liftQ D i j) (b : Bits) :
    Realizes cs (p ∘ flip b) := by
  obtain ⟨q,hq,fit⟩ := tables b
  refine ⟨hp.1.comp (flip_invol b).injective,?_⟩
  intro c hc
  refine (Atlas.nonhand (p := q) (q := p ∘ flip b) (metric_rows c hc) ?_).mp (fit.2 c hc)
  intro i _ j _
  exact (hq i j).trans (hd (flip b i) (flip b j)).symm

theorem eight : count cs = some 8 := by
  obtain ⟨p,hd,hp⟩ := witness
  let e : Fin 8 ≃ Bits := (Fintype.equivFinOfCardEq (show Fintype.card Bits = 8 by decide)).symm
  refine (count_exact _ _).mpr ⟨fun i => p ∘ flip (e i),fun _ => preserves hp hd _,?_,?_⟩
  · intro i j fit
    have refl : Proper (p ∘ flip (e i)) (p ∘ flip (e i)) := (values_iff _ _).mp rfl
    exact e.injective (flip_injective ((paired hp).unique (flip_ok _) (flip_ok _) refl fit))
  intro q hq
  obtain ⟨f,⟨ok,fit⟩,_⟩ := one_geometry hq hp
  obtain ⟨b,hb⟩ := flip_complete ok f.injective
  refine ⟨e.symm b,?_⟩
  change Proper q (p ∘ flip (e (e.symm b)))
  rw [e.apply_symm_apply,← hb]
  exact fit

private theorem from_rows {d : Lens.Intake.Admit.Plan} {str : String}
    {n k : ℕ} {rows : List (Constraint (Fin n))}
    (ready : (prepareM d true str).out = .ready rows) (h : count rows = some k) :
    (runM d true str).out = .finite k := by
  change (finishM (prepareM d true str).out).out = _
  rw [ready]
  change report (Chord.acceleratedM rows).out = _
  rw [(Chord.accelerated_spec rows).1,h]
  rfl

theorem triangle_count : (runM (triangle []) true "C1CC1").out = .finite 8 :=
  from_rows (d := triangle []) (str := "C1CC1") (n := 9) (rows := cs) (k := 8) compiled eight

assert_kernel_only flip_ok
assert_kernel_only flip_invol
assert_kernel_only flip_injective
assert_kernel_only flip_complete
assert_kernel_only tables
assert_kernel_only preserves
assert_kernel_only eight
assert_kernel_only triangle_count

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Replay.Cyclo
