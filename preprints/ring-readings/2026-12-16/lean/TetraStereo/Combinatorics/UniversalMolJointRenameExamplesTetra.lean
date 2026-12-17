import TetraStereo.Combinatorics.UniversalMolJointRename
import TetraStereo.Combinatorics.UniversalMolJointTriadTetraSource

/-!
# A single transposition identifies both labelled poses of the unit tetrahedron

The rows admit every permutation of the four sites. The smaller scheme
used here fixes sites 0 and 1 individually and permits exchanging 2 and 3.
This already identifies the two opposite signs of the determinant.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Phosphorus
open HexagonStrip HexagonCage Triad.Tetra

def swap : Fin 4 → Fin 4 := ![0,1,3,2]

theorem twice : swap ∘ swap = id := by
  funext i
  fin_cases i <;> rfl

def scheme : Scheme 4 where
  moves := [id,swap]
  identity := by simp
  comp := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro g h (rfl|rfl) (rfl|rfl) <;> simp [twice]
  inverse := by
    intro g hg
    refine ⟨g,hg,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl <;> simp [twice]

theorem realized : ∃ p, Realizes rows p := by
  obtain ⟨p,_,hp,_⟩ := both
  exact ⟨p,hp⟩

variable {p q : Fin 4 → V}

theorem preserves (hp : Realizes rows p) {g : Fin 4 → Fin 4} (inj : Function.Injective g) :
    Realizes rows (p ∘ g) := by
  have met : ∀ c ∈ rows, Atlas.IsMetric c := by
    simp [rows,Atlas.IsMetric]
  refine ⟨hp.1.comp inj,fun c hc => ?_⟩
  refine (Atlas.nonhand (p := p) (q := p ∘ g) (met c hc) ?_).mp (hp.2 c hc)
  intro i _ j _
  by_cases e : i = j
  · simp [e]
  rw [Function.comp_apply,Function.comp_apply,metric hp i j e,metric hp _ _ (inj.ne e)]

theorem swap_negates (p : Fin 4 → V) : orient (p ∘ swap) = -orient p := by
  change volumeAt 0 p 1 3 2 = -volumeAt 0 p 1 2 3
  simp [volumeAt,det]
  ring

theorem related_of_swap (G : Scheme 4) (hm : swap ∈ G.moves)
    (hp : Realizes rows p) (hq : Realizes rows q) : Related G p q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((square hp).trans (square hq).symm) with e|e
  · exact of_proper G ((proper hp hq).mpr e)
  refine ⟨swap,hm,(proper hp (preserves hq (G.bijective hm).1)).mpr ?_⟩
  rw [swap_negates,e]

theorem related (hp : Realizes rows p) (hq : Realizes rows q) : Related scheme p q :=
  related_of_swap scheme (by simp [scheme]) hp hq

assert_kernel_only twice
assert_kernel_only realized
assert_kernel_only preserves
assert_kernel_only swap_negates
assert_kernel_only related_of_swap
assert_kernel_only related

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Phosphorus
