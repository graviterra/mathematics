import TetraStereo.Combinatorics.UniversalPatchProgram

/-! # Building the six inequalities from shared Cartesian positions

Positions are rational data. Within each pose the same lookup is used
by every bond and carrier. A request supplies the endpoint and carrier
order and two closed squared thresholds.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonStrip HexagonCage.Runtime
open scoped InnerProductSpace

structure Request (I : Type) where
  probe : Pose.Probe I
  axial : ℚ
  margin : ℚ

variable {I : Type}

noncomputable def positions (p : I → Q) : I → V := fun i => lift (p i)

def Request.read (p : I → Q) (x : Request I) : Reading :=
  let site := x.probe.site
  let a := p site.b - p site.a
  let r := fun j =>
    let arm := site.arms x.probe.order j
    cross a (p arm.2 - p arm.1)
  ⟨⟨a,r⟩,x.axial,x.margin⟩

def Request.Holds (p : I → V) (x : Request I) (m : V) :=
  0 ≤ x.axial ∧ 0 < x.margin ∧ Pose.Relax.Accepts
    (p x.probe.site.b - p x.probe.site.a)
    (x.probe.site.normals x.probe.order p) m x.axial x.margin false

theorem lift_sub (a b : Q) : lift (a-b) = lift a - lift b := by
  ext i
  simp [lift]

theorem read_iff (p : I → Q) (x : Request I) (m : V) :
    (x.read p).Holds m ↔ x.Holds (positions p) m := by
  have a (f : Pose.Erase.Frame) : f.a = lift f.axis := rfl
  have b (f : Pose.Erase.Frame) (j) : f.r j = lift (f.rays j) := rfl
  have e : (x.read p).frame.r = x.probe.site.normals x.probe.order (positions p) := by
    funext j
    rw [b]
    simp only [Request.read,lift_cross,lift_sub,positions,Twist.Site.normals]
  rw [Reading.Holds,e,a]
  simp only [Request.read,Request.Holds,lift_sub,positions]

def pack (ps : List (I → Q)) (xs : List (Request I)) :=
  ps.flatMap fun p => xs.map (Request.read p)

def Good (ps : List (I → Q)) (xs : List (Request I)) (m : V) :=
  ‖m‖^2 = 1 ∧ ∀ p ∈ ps, ∀ x ∈ xs, x.Holds (positions p) m

def find (ps : List (I → Q)) (xs : List (Request I)) :=
  (concatMap ps fun p => emit xs fun x => unitOp (x.read p)).next run

def findCost (p n : ℕ) := loop p (loop n 1 + n) + cost (p*n) + 1

theorem find_spec (ps : List (I → Q)) (xs : List (Request I)) :
    (find ps xs).out = (run (pack ps xs)).out ∧
    (find ps xs).steps = findCost ps.length xs.length := by
  have count : (pack ps xs).length = ps.length * xs.length := by
    induction ps with
    | nil => simp [pack]
    | cons p ps ih =>
      change (xs.map _ ++ pack ps xs).length = _
      rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,add_comm]
  have e : (concatMap ps fun p => emit xs fun x => unitOp (x.read p)).out = pack ps xs := rfl
  simp only [find,Meter.next,e,(run_spec _).2,count,findCost]
  simp only [concatMap,emit,unitOp,cells_const,List.length_map,and_self]

theorem pack_iff (ps : List (I → Q)) (xs : List (Request I)) (m : V) :
    Fits (pack ps xs) m ↔ Good ps xs m := by
  simp only [Fits,pack,Good,List.forall_mem_flatMap,List.forall_mem_map,read_iff]

theorem find_none (ps : List (I → Q)) (xs : List (Request I)) :
    (find ps xs).out = none ↔ ¬∃ m, Good ps xs m := by
  rw [(find_spec ps xs).1,rejects]
  simp only [pack_iff]

theorem find_some (ps : List (I → Q)) (xs : List (Request I)) (z : Root)
    (e : (find ps xs).out = some z) :
    Good ps xs z.point ∧ Well z ∧
      ∀ i, IsIntegral ℚ (z.point i) ∧ (minpoly ℚ (z.point i)).natDegree ≤ 8 := by
  rw [(find_spec ps xs).1] at e
  rw [← pack_iff]
  exact returns _ _ e

assert_kernel_only read_iff
assert_kernel_only find_spec
assert_kernel_only find_none
assert_kernel_only find_some
end TetraStereo.Combinatorics.Universal.Patch
