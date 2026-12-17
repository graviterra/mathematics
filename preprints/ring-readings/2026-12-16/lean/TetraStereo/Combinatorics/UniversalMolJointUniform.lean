import TetraStereo.Combinatorics.UniversalMolJointBook
import TetraStereo.Combinatorics.UniversalMolJointAtlas
import TetraStereo.Combinatorics.UniversalMolJointSwitch
import TetraStereo.Combinatorics.UniversalMolJointSpread

/-!
# One decoder for all poses if each pose has some exact replay

The forward implication uses the ring's entire feasible set. A
different pivot may become active at every root. A single polynomial
switch handles them all, including collinear specializations.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonStrip HexagonCage Moment Lens.Transport

open Axis
variable {n : ℕ} (cs : List (Constraint (Fin n)))

def universalWord (is : List (Fin n)) : Word (Fin n) Scalar :=
  match is with
  | o::r::xs => stitch (carrier cs) (diagonal cs o r) (patch cs o r) (o::r::xs)
  | _ => frameBlank

theorem universalWord_spec (fin : FinitePoses cs) {is : List (Fin n)}
    (full : ∀ i, i ∈ is) (nd : is.Nodup) : Uniform cs (universalWord cs is) := by
  intro p fit
  have small (same : ∀ i j, p i = p j) :
      let w := (frameBlank (I := Fin n)).eval (probe cs p)
      0 < w.d ∧ 0 < w.h ∧ Proper p w.coords :=
    ⟨by simp [Word.eval,frameBlank],by simp [Word.eval,frameBlank],blank_spec same _⟩
  rcases is with _|⟨o,_|⟨r,xs⟩⟩
  · exact small (fun i _ => False.elim (List.not_mem_nil (full i)))
  · exact small fun i j => congrArg p
      ((List.mem_singleton.mp (full i)).trans (List.mem_singleton.mp (full j)).symm)
  have ne : r ≠ o := by
    intro eq
    exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl eq.symm))
  have root := support_root cs fin ((support_iff cs _).mpr ⟨p,fit,rfl⟩)
  obtain ⟨j,h,ok⟩ := stitch_spec (c := carrier cs) root _ (patch cs o r)
    (diagonal_nonneg cs fin fit o r) (o::r::xs)
  rw [universalWord,h]
  refine patch_spec cs fin fit ne (j := j) ?_
  cases j with
  | some _ => exact ok
  | none => exact fun i => ok i (full i)

def book : Book n := catalogue cs (universalWord cs (List.finRange n))

theorem book_iff : (book cs).Complete cs ↔ FinitePoses cs :=
  ⟨fun h => (all_replay_iff cs).mp h.all_replay,
    fun f => catalogue_complete f (universalWord_spec cs f List.mem_finRange (List.nodup_finRange n))⟩

theorem uniformization :
    (∀ p, Realizes cs p → Replays cs p) ↔ ∃ b : Book n, b.Complete cs :=
  ⟨fun h => ⟨book cs,(book_iff cs).mpr ((all_replay_iff cs).mp h)⟩,
    fun ⟨_,h⟩ => h.all_replay⟩

theorem book_size (fin : FinitePoses cs) : count cs = some (book cs).ranks.length := by
  have h := (finite_iff cs).mpr fin
  have bij := Sheets.pack_bijection _ (query cs) feature (labels n)
    (covers_coordinates _ List.mem_finRange) (labels_full n) h
  refine (count_some_iff cs _).mpr ⟨h,?_⟩
  change (Sheets.observations (query cs) feature).ncard = (Sheets.scalarRanks (support cs)).length
  rw [Sheets.scalarRanks_size _ (support_finite cs fin),← bij.injOn.ncard_image,bij.image_eq]
  rfl

def solve : Pair n ⊕ Book n :=
  match spread cs with
  | some j => .inl j
  | none => .inr (book cs)

theorem solve_book {b : Book n} (h : solve cs = .inr b) :
    b.Complete cs ∧ count cs = some b.ranks.length := by
  unfold solve at h
  split at h
  · contradiction
  next no =>
    obtain rfl := Sum.inr.inj h
    have fin := (spread_none_iff cs).mp no
    exact ⟨(book_iff cs).mpr fin,book_size cs fin⟩

theorem solve_pair {ij : Pair n} (h : solve cs = .inl ij) :
    count cs = none ∧ ij.1 ≠ ij.2 ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ t ∈ Set.Ioo a b,
      (∃ p, Realizes cs p ∧ t = sqTable p ij.1 ij.2) ∧
      ((∃ q, Replays cs q ∧ t = sqTable q ij.1 ij.2) ↔ IsAlgebraic ℚ t) := by
  unfold solve at h
  split at h
  next yes =>
    obtain rfl := Sum.inl.inj h
    exact ⟨(spread_some_iff_count_none cs).mp ⟨_,yes⟩,spread_some cs yes⟩
  contradiction

assert_kernel_only universalWord_spec
assert_kernel_only book_iff
assert_kernel_only uniformization
assert_kernel_only book_size
assert_kernel_only solve_book
assert_kernel_only solve_pair
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
