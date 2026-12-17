import TetraStereo.Combinatorics.UniversalMolJointImage
import TetraStereo.Combinatorics.UniversalMolJointPackField
import TetraStereo.Combinatorics.UniversalMolJointField
import TetraStereo.Combinatorics.UniversalMolJointUni

/-!
# Discarding extrinsic coordinates by recompressing only axial readings

The second compression uses a separate selected real root for each
reading before folding them together. It is therefore insensitive to
any additional field that carried the first Cartesian sample.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell

open Axis
variable {I K : Type}

abbrev Slot (I : Type) := Bool ⊕ Coord I

def slots (is : List I) : List (Slot I) :=
  .inl false :: .inl true :: (coordinates is).map Sum.inr

theorem covers_slots {is : List I} (full : ∀ i, i ∈ is) (s : Slot I) : s ∈ slots is := by
  match s with
  | .inl false => exact List.mem_cons_self
  | .inl true => exact List.mem_cons_of_mem _ List.mem_cons_self
  | .inr j => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j,covers_coordinates is full j,rfl⟩))

def entry (w : Word I K) : Slot I → K
  | .inl false => w.d
  | .inl true => w.h
  | .inr (i,j) => ![w.a i,w.y i,w.z i] j

def assemble (e : Slot I → K) : Word I K :=
  ⟨e (.inl false),e (.inl true),fun i => e (.inr (i,0)),
    fun i => e (.inr (i,1)),fun i => e (.inr (i,2))⟩

theorem entry_written (F : IntermediateField ℚ ℝ) (w : Word I ℝ) :
    (∀ s, entry w s ∈ F) ↔ Written F w := by
  refine ⟨fun h => ⟨h (.inl false),h (.inl true),fun i => h (.inr (i,0)),
    fun i => h (.inr (i,1)),fun i => h (.inr (i,2))⟩,?_⟩
  rintro ⟨d,h,a,y,z⟩ (b|⟨i,j⟩)
  · cases b <;> assumption
  fin_cases j
  · exact a i
  · exact y i
  · exact z i

def pins (is : List I) (c : RootCode) (w : Word I Scalar) : Choice.Record (Slot I) :=
  (slots is).map fun s => (s,image c (entry w s))

theorem pins_spec {c : RootCode} {t : ℝ} (ht : Represents c t) (is : List I)
    (w : Word I Scalar) : Choice.States (pins is c w) (entry (w.eval t)) := by
  intro a ha
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
  have g := image_spec ht (entry w s)
  rcases s with b|⟨i,j⟩
  · cases b <;> exact g
  fin_cases j <;> exact g

def rebase (is : List I) (c : RootCode) (w : Word I Scalar) := pack (pins is c w)

variable [DecidableEq I]

def rebuild (z : Bundle (Slot I)) := assemble (lookup z.terms)

theorem rebase_spec {is : List I} (full : ∀ i, i ∈ is) {c : RootCode} {t : ℝ}
    (ht : Represents c t) (w : Word I Scalar) :
    let z := rebase is c w
    ∃ u, Represents z.code u ∧ (rebuild z).eval u = w.eval t ∧
      ∀ F : IntermediateField ℚ ℝ, u ∈ F ↔ Written F (w.eval t) := by
  have st := pins_spec ht is w
  have all (s : Slot I) : s ∈ (pins is c w).map Prod.fst :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨s,covers_slots full s,rfl⟩,rfl⟩
  obtain ⟨u,hu,g⟩ := pack_spec st
  refine ⟨u,hu,?_,fun F => ?_⟩
  · have e : (fun s => (lookup (pack (pins is c w)).terms s).eval (fun _ => u)) =
        entry (w.eval t) := funext (fun s => g s (all s))
    change assemble (fun s => (lookup (pack (pins is c w)).terms s).eval (fun _ => u)) = _
    rw [e]
    rfl
  rw [pack_field st hu,← entry_written]
  exact ⟨fun h s => h s (all s),fun h s _ => h s⟩

assert_kernel_only covers_slots
assert_kernel_only entry_written
assert_kernel_only pins_spec
assert_kernel_only rebase_spec
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
