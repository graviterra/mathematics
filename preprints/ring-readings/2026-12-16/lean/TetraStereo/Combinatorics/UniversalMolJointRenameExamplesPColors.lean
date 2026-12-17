import TetraStereo.Combinatorics.UniversalMolJointRenameExamplesTetra
import TetraStereo.Combinatorics.UniversalMolJointRenameGraph
import TetraStereo.Combinatorics.UniversalMolJointRenameReps

/-!
# Distinguishing the mirror pair by site colors

Allow all permutations preserving site colors on the complete graph.
A repeated color supplies a transposition and collapses both signs of
the oriented volume. If every site has its own color, the two signs
remain distinct. This uses only the unit tetrahedron model.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Phosphorus
open HexagonStrip HexagonCage Triad.Tetra

set_option maxHeartbeats 1200000 in
private theorem negates_lt (p : Fin 4 → V) (i j : Fin 4) (lt : i < j) :
    orient (p ∘ Equiv.swap i j) = -orient p := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp +decide [orient,volumeAt,det,Equiv.swap_apply_def]
    ring

theorem negates (p : Fin 4 → V) {i j : Fin 4} (ne : i ≠ j) :
    orient (p ∘ Equiv.swap i j) = -orient p := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact negates_lt p i j lt
  rw [Equiv.swap_comm]
  exact negates_lt p j i gt

variable {A : Type} [DecidableEq A] (color : Fin 4 → A)

def allMoves := graph color (fun _ _ => ())

theorem repeated {i j : Fin 4} (same : color i = color j) (ne : i ≠ j)
    {p q : Fin 4 → V} (hp : Realizes rows p) (hq : Realizes rows q) :
    Related (allMoves color) p q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((square hp).trans (square hq).symm) with e|e
  · exact of_proper _ ((proper hp hq).mpr e)
  refine ⟨Equiv.swap i j,(mem_graph _ _ _).mpr ⟨(Equiv.swap i j).bijective,?_,fun _ _ => rfl⟩,
    (proper hp (preserves hq (Equiv.swap i j).injective)).mpr ?_⟩
  · intro k
    by_cases a : k = i
    · simpa [a] using same.symm
    by_cases b : k = j
    · simpa [b] using same
    simp [Equiv.swap_apply_def,a,b]
  rw [negates q ne,e]

theorem distinct (inj : Function.Injective color) (p q : Fin 4 → V) :
    Related (allMoves color) p q ↔ Proper p q := by
  refine ⟨?_,of_proper _⟩
  rintro ⟨g,hg,pr⟩
  have e : g = id := funext fun i => inj (((mem_graph _ _ _).mp hg).2.1 i)
  rwa [e,Function.comp_id] at pr

def countByColor : ℕ :=
  if ∀ i j, color i = color j → i = j then 2 else 1

theorem census_color :
    Representatives (allMoves color) (countByColor color) (Realizes rows) := by
  unfold countByColor
  split
  · rename_i inj
    obtain ⟨p,hp,sep,all⟩ := (count_exact _ _).mp two
    refine ⟨p,hp,fun i j pr => sep _ _ ((distinct color (fun _ _ => inj _ _) _ _).mp pr),?_⟩
    intro q hq
    obtain ⟨i,pr⟩ := all q hq
    exact ⟨i,of_proper _ pr⟩
  rename_i h
  push Not at h
  obtain ⟨i,j,same,ne⟩ := h
  obtain ⟨p,hp⟩ := realized
  exact ⟨fun _ => p,fun _ => hp,fun _ _ _ => Subsingleton.elim _ _,
    fun _ hq => ⟨0,repeated color same ne hq hp⟩⟩

#guard countByColor ![0,1,2,3] = 2
#guard countByColor ![0,1,2,0] = 1
#guard countByColor ![0,0,0,0] = 1

assert_kernel_only negates
assert_kernel_only repeated
assert_kernel_only distinct
assert_kernel_only census_color

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Phosphorus
