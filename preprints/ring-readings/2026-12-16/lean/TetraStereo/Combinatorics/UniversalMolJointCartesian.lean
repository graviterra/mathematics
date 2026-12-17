import TetraStereo.Combinatorics.UniversalMolJointPackMeter
import TetraStereo.Combinatorics.UniversalChoiceStereo
import TetraStereo.Combinatorics.UniversalMeterStereo
import TetraStereo.Combinatorics.UniversalChoiceMeter

/-!
# Sampling and packing all Cartesian coordinates from a mixed request

Each selected coordinate is pinned before sampling the next one.
This intermediate point still depends on the Cartesian frame.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell HexagonCage.Runtime

open Universal.Work
variable {n : ℕ}

def vectors {I : Type} [DecidableEq I] (z : Bundle (Coord I)) (i : I) : Vec Unit :=
  fun j => lookup z.terms (i,j)

def sample (is : List (Fin n)) (cs : List (Constraint (Fin n))) :=
  (Choice.stereo is cs).map pack

theorem sample_none {is : List (Fin n)} (full : ∀ i, i ∈ is)
    (cs : List (Constraint (Fin n))) :
    sample is cs = none ↔ ∀ p, ¬ Realizes cs p := by
  rw [sample,Option.map_eq_none_iff,Choice.stereo_none _ _ full]

theorem sample_some {is : List (Fin n)} (full : ∀ i, i ∈ is)
    {cs : List (Constraint (Fin n))} {z : Bundle (Coord (Fin n))} (h : sample is cs = some z) :
    ∃ t, Represents z.code t ∧
      Realizes cs (fun i => Vec.realize (fun _ => t) (vectors z i)) := by
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨tags,x,hx,fit⟩ := Choice.extract_some (covers_coordinates is full)
    (f := UniversalStereo.compile is cs) hr
  obtain ⟨t,ht,g⟩ := pack_spec hx
  have e : (fun i => Vec.realize (fun _ => t) (vectors (pack r) i)) = decode x := by
    funext i
    ext j
    exact g (i,j) (by rw [tags]; exact covers_coordinates is full _)
  refine ⟨t,ht,?_⟩
  rw [e]
  exact (compile_iff _ _ _ full).mp fit

def sampleM (is : List (Fin n)) (cs : List (Constraint (Fin n))) :=
  ((stereoVarsM is).both (stereoCompileM is cs) Prod.mk).next fun z =>
    (Choice.produceM z.1 z.2).next fun
      | none => unitOp none
      | some r => (packM r).localOp some

def sampleCost (is : List (Fin n)) (cs : List (Constraint (Fin n))) :=
  1 + is.length * 11 + (stereoCompileM is cs).steps + 1 +
    (Choice.produceCost (coordinates is) (UniversalStereo.compile is cs) +
      (match Choice.stereo is cs with
       | none => 1
       | some r => packCost r + 1) + 1) + 1

@[simp] theorem sampleM_out (is : List (Fin n)) (cs : List (Constraint (Fin n))) :
    (sampleM is cs).out = sample is cs := by
  simp only [sampleM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,Choice.produceM_out,
    sample,Choice.stereo,Choice.extract]
  cases Choice.produce Choice.pickCode (coordinates is) (UniversalStereo.compile is cs) <;>
    simp only [unitOp,Meter.localOp,packM_out,Option.map]

theorem sampleM_steps (is : List (Fin n)) (cs : List (Constraint (Fin n))) :
    (sampleM is cs).steps = sampleCost is cs := by
  simp only [sampleM,Meter.next,Meter.both,stereoVarsM_out,stereoCompileM_out,Choice.produceM_out,
    sampleCost,stereoVarsM_steps,Choice.produceM_steps,Choice.stereo,Choice.extract]
  cases Choice.produce Choice.pickCode (coordinates is) (UniversalStereo.compile is cs) <;>
    simp only [unitOp,Meter.localOp,packM_steps]

assert_kernel_only sample_none
assert_kernel_only sample_some
assert_kernel_only sampleM_out
assert_kernel_only sampleM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
