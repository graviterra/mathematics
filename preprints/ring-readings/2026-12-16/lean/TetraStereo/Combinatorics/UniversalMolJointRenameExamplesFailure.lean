import TetraStereo.Combinatorics.UniversalMolJointRenameExamplesPColors
import TetraStereo.Combinatorics.UniversalMolJointRenameExamplesSharp

/-!
# Both obstructions to division occur already in a regular tetrahedron

On the same coordinates an even permutation can be a proper rotation,
while an odd permutation reverses a prescribed handedness. Control the
two effects separately by restricting the exchange policy and by adding
one signed row. The resulting four cases realize all truth values of
stability and freeness.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Phosphorus
open HexagonStrip HexagonCage Triad.Tetra Division

def unmarked := allMoves (fun _ => ())

def positiveRows : List (Constraint (Fin 4)) := .hand 0 1 2 3 .positive :: rows

theorem positive_iff (p : Fin 4 → V) :
    Realizes positiveRows p ↔ Realizes rows p ∧ 0 < orient p := by
  simp only [Realizes,positiveRows,List.forall_mem_cons]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem positive_realized : ∃ p, Realizes positiveRows p := by
  obtain ⟨p,_,hp,_,ep,_⟩ := both
  exact ⟨p,(positive_iff _).mpr ⟨hp,by rw [ep]; positivity⟩⟩

theorem stable_rows (G : Scheme 4) : Stable G rows :=
  fun _ hp _ hg => preserves hp (G.bijective hg).1

theorem unstable {G : Scheme 4} (hg : swap ∈ G.moves) : ¬ Stable G positiveRows := by
  obtain ⟨p,hp⟩ := positive_realized
  intro h
  have neg := ((positive_iff _).mp (h p hp swap hg)).2
  rw [swap_negates] at neg
  exact (not_lt.mpr (neg_nonpos.mpr (((positive_iff p).mp hp).2.le))) neg

theorem free_small {cs : List (Constraint (Fin 4))}
    (sub : ∀ p, Realizes cs p → Realizes rows p) : Free scheme cs := by
  intro p hp g hg h hh pr
  have eq := ((sameShape_iff 0 _ _).mpr pr).2 1 2 3
  change orient (p ∘ g) = orient (p ∘ h) at eq
  have nz : orient p ≠ 0 := by
    intro z
    have e := square (sub p hp)
    rw [z] at e
    norm_num at e
  simp only [scheme,List.mem_cons,List.not_mem_nil,or_false] at hg hh
  rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;> try rfl
  all_goals
    rw [Function.comp_id,swap_negates] at eq
    exact (nz (by linarith)).elim

theorem nonfree_large {cs : List (Constraint (Fin 4))}
    (has : ∃ p, Realizes cs p ∧ Realizes rows p) : ¬ Free unmarked cs := by
  obtain ⟨p,hp,hq⟩ := has
  let g := Equiv.swap (0 : Fin 4) 1
  have gm : (g : Fin 4 → Fin 4) ∈ unmarked.moves :=
    (mem_graph _ _ _).mpr ⟨g.bijective,fun _ => rfl,fun _ _ => rfl⟩
  have sm : swap ∈ unmarked.moves :=
    (mem_graph _ _ _).mpr ⟨scheme.bijective (by simp [scheme]),fun _ => rfl,fun _ _ => rfl⟩
  intro free
  have pr : Proper (p ∘ g) (p ∘ swap) := by
    apply (proper (preserves hq g.injective) (preserves hq (unmarked.bijective sm).1)).mpr
    rw [swap_negates]
    exact negates p (by decide : (0 : Fin 4) ≠ 1)
  have same := free p hp _ gm _ sm pr
  have bad : (1 : Fin 4) = 0 := congrFun same 0
  exact (by decide : (1 : Fin 4) ≠ 0) bad

theorem independent :
    (Stable scheme rows ∧ Free scheme rows) ∧
    (Stable unmarked rows ∧ ¬ Free unmarked rows) ∧
    (¬ Stable scheme positiveRows ∧ Free scheme positiveRows) ∧
    (¬ Stable unmarked positiveRows ∧ ¬ Free unmarked positiveRows) := by
  obtain ⟨p,hp⟩ := positive_realized
  have hq := ((positive_iff _).mp hp).1
  have sm : swap ∈ scheme.moves := by simp [scheme]
  have um : swap ∈ unmarked.moves :=
    (mem_graph _ _ _).mpr ⟨scheme.bijective sm,fun _ => rfl,fun _ _ => rfl⟩
  exact ⟨⟨stable_rows _,free_small (fun _ h => h)⟩,
    ⟨stable_rows _,nonfree_large ⟨p,hq,hq⟩⟩,
    ⟨unstable sm,free_small (fun _ h => ((positive_iff _).mp h).1)⟩,
    ⟨unstable um,nonfree_large ⟨p,hp,hq⟩⟩⟩

assert_kernel_only positive_iff
assert_kernel_only positive_realized
assert_kernel_only stable_rows
assert_kernel_only unstable
assert_kernel_only free_small
assert_kernel_only nonfree_large
assert_kernel_only independent

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Phosphorus
