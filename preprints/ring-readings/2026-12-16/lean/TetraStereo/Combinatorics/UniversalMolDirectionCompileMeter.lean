import TetraStereo.Combinatorics.UniversalMolDirectionCompile
import TetraStereo.Combinatorics.UniversalMolMeterBuild

/-!
# Eager work for compiling directional rows

The caller supplies the materialized bond list and stored atom count.
Filter the list twice, sharing both results. Compute the complete axes
once for the coverage test. Independently gather all touched axes and
charge both arm scans at each, even on rejection. After a scan the
two-carrier template inspects at most three cells and emits at most
three rows. Appends pay for every copied row.

The two initial filtered lists are disjoint as occurrences. The bound
uses this fact to limit the quadratic interaction of their lengths.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection
open OneCenter HexagonCage.Runtime
open MolQuery (Rows)

variable (m : RawMolecule)

private theorem axis_length (d : RawBond) {cs : Rows m} (h : axis? m d = some cs) :
    cs.length ≤ 3 := by
  unfold axis? at h
  cases a : end? m.atomCount d.source (arms m d.source d.target) <;>
    cases b : end? m.atomCount d.target (arms m d.target d.source) <;> simp [a,b] at h
  subst cs
  exact emit_length ..

private theorem collect_length (xs : List RawBond) {cs : Rows m}
    (h : collect m xs = some cs) : cs.length ≤ 3 * xs.length := by
  induction xs generalizing cs with
  | nil => simp [collect] at h; subst cs; simp
  | cons d ds ih =>
    rw [collect] at h
    cases a : axis? m d with
    | none => simp [a] at h
    | some r =>
      cases b : collect m ds with
      | none => simp [a,b] at h
      | some s =>
        simp [a,b] at h
        subst cs
        rw [List.length_append,List.length_cons]
        have := axis_length m d a
        have := ih b
        omega

theorem compile_length {ds : Rows m} (h : compile? m = some ds) :
    ds.length ≤ 3 * m.bonds.length := by
  unfold compile? at h
  dsimp only at h
  split at h
  · exact (collect_length m _ h).trans (Nat.mul_le_mul_left _
      ((List.length_filter_le ..).trans (List.length_filter_le ..)))
  · contradiction

private def endM (a b : ℕ) : Meter (Option (End m.atomCount)) :=
  (Meter.mk (arms m a b) (cells m.bonds fun _ => 1)).localOp (end? m.atomCount a)

private def axisM (d : RawBond) : Meter (Option (Rows m)) :=
  (endM m d.source d.target).both (endM m d.target d.source) fun a b => do
    return emitRows (← a) (← b)

private def axisCost (e : ℕ) := (loop e 1 + 1) + (loop e 1 + 1) + 1

private theorem axis_steps (d : RawBond) :
    (axisM m d).steps = axisCost m.bonds.length := by
  simp only [axisM,endM,Meter.both,Meter.localOp,cells_const,axisCost]

private def joinM {A : Type} (x y : Meter (Option (List A))) :=
  (x.both y Prod.mk).next fun
    | (some r, some s) =>
      (HexagonCage.Runtime.append (unitOp r) (unitOp s)).localOp some
    | _ => unitOp none

private theorem join_out {A : Type} (x y : Meter (Option (List A))) :
    (joinM x y).out = (do return (← x.out) ++ (← y.out)) := by
  simp only [joinM,Meter.next,Meter.both]
  cases x.out <;> cases y.out <;> rfl

private theorem join_steps {A : Type} (x y : Meter (Option (List A)))
    (bound : ∀ r, x.out = some r → r.length ≤ 3) :
    (joinM x y).steps ≤ x.steps + y.steps + 9 := by
  simp only [joinM,Meter.next,Meter.both]
  cases h : x.out with
  | none => cases y.out <;> simp only [unitOp] <;> omega
  | some r =>
    have := bound _ h
    cases y.out <;> simp only [unitOp,HexagonCage.Runtime.append,Meter.localOp] <;> omega

private def collectM : List RawBond → Meter (Option (Rows m))
  | [] => unitOp (some [])
  | d :: ds => joinM (axisM m d) (collectM ds)

private theorem collect_out (ds : List RawBond) : (collectM m ds).out = collect m ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [collectM,join_out,ih]; rfl

private theorem collect_steps (ds : List RawBond) :
    (collectM m ds).steps ≤ loop ds.length (axisCost m.bonds.length + 8) := by
  induction ds with
  | nil => simp [collectM,loop,unitOp]
  | cons d ds ih =>
    rw [collectM]
    refine (join_steps _ _ (fun _ h => axis_length m d h)).trans ?_
    rw [axis_steps,List.length_cons,loop,Nat.succ_mul]
    unfold loop at ih
    omega

private def tablesM :=
  (select m.bonds fun e => unitOp e.kind.directional?.isSome).both
    (select m.bonds fun e => unitOp (e.kind == .double)) Prod.mk

private def accountedM (ms ds : List RawBond) : Meter Bool :=
  (select ds fun d =>
    (forAny ms fun e => unitOp (wing e d.source d.target)).and
      (forAny ms fun e => unitOp (wing e d.target d.source))).next fun full =>
    forAll ms fun e => forAny full fun d => unitOp (near e d)

private def touchedM (ms ds : List RawBond) :=
  select ds fun d => forAny ms fun e => unitOp (near e d)

def compileM : Meter (Option (Rows m)) :=
  (tablesM m).next fun t =>
    (accountedM t.1 t.2).both ((touchedM t.1 t.2).next (collectM m))
      fun ok rows => if ok then rows else none

theorem compile_out : (compileM m).out = compile? m := by
  change (if accounted (markers m) (axes m) then (collectM m (touched m)).out else none) = _
  rw [collect_out]
  rfl

private theorem disjoint_counts :
    (markers m).length + (axes m).length ≤ m.bonds.length := by
  unfold markers axes
  induction m.bonds with
  | nil => simp
  | cons e es ih =>
    cases h : e.kind <;>
      simp [h,ParsedBondKind.directional?] at ih ⊢ <;> omega

private def scans (e u d : ℕ) :=
  (loop e 1 + loop e 1 + 1) +
    ((loop d (loop u 1 + loop u 1 + 1) + loop u (loop d 1) + 1) +
      (loop d (loop u 1) + loop d (axisCost e + 8) + 1) + 1) + 1

private theorem before_size :
    (compileM m).steps ≤ scans m.bonds.length (markers m).length (axes m).length := by
  have t : (tablesM m).out = (markers m,axes m) := rfl
  have c : (tablesM m).steps = loop m.bonds.length 1 + loop m.bonds.length 1 + 1 := by
    simp only [tablesM,Meter.both,select,unitOp,cells_const]
  have a (ms ds : List RawBond) : (accountedM ms ds).steps ≤
      loop ds.length (loop ms.length 1 + loop ms.length 1 + 1) +
      loop ms.length (loop ds.length 1) + 1 := by
    simp only [accountedM,Meter.next,select,Meter.and,Meter.both,forAny,forAll,unitOp,cells_const]
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (loop_mono le_rfl (loop_mono (List.length_filter_le ..) le_rfl)) _) _
  have b (ms ds : List RawBond) : ((touchedM ms ds).next (collectM m)).steps ≤
      loop ds.length (loop ms.length 1) + loop ds.length (axisCost m.bonds.length + 8) + 1 := by
    simp only [touchedM,select,forAny,unitOp,Meter.next,cells_const]
    exact Nat.add_le_add_right (Nat.add_le_add_left
      ((collect_steps m _).trans (loop_mono (List.length_filter_le ..) le_rfl)) _) _
  simp only [compileM,Meter.next,t,c,Meter.both,scans]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add (a _ _) (b _ _)) _) _) _

def compileCost (e : ℕ) := 9 * e ^ 2 / 2 + 24 * e + 11

private theorem budget (e u d : ℕ) (h : u + d ≤ e) : scans e u d ≤ compileCost e := by
  have q : 24*e*d ≤ 9*e^2 + 16*d^2 := by
    have z := sq_nonneg (3*(e : ℤ) - 4*(d : ℤ))
    zify
    nlinarith
  have s : 2 * scans e u d ≤ 9*e^2 + 48*e + 22 := by
    unfold scans axisCost loop
    nlinarith [Nat.mul_le_mul_right d h]
  unfold compileCost
  omega

theorem compile_steps : (compileM m).steps ≤ compileCost m.bonds.length :=
  (before_size m).trans (budget _ _ _ (disjoint_counts m))

assert_kernel_only compile_length
assert_kernel_only compile_out
assert_kernel_only compile_steps
end TetraStereo.Combinatorics.UniversalStereo.MolDirection
