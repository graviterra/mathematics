import TetraStereo.Combinatorics.ActiveDetect
import TetraStereo.Combinatorics.ActiveTags
import TetraStereo.Combinatorics.SlotEleven

/-! # At least five silent normals at the 124-vertex endpoint -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction Module
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}

theorem silent_count (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (rules : NormalRules b f) (ht : PrivateLift b T)
    (large : 11 ≤ (nontrivialPeaks b).card) :
    5 ≤ ((nontrivialPeaks b).filter (SilentAt b f T)).card := by
  refine five_silent large rules.ind ?_
  intro F _ act
  unfold SilentAt at act
  push_neg at act
  obtain ⟨G,hG,x,nz⟩ := act
  obtain ⟨l,nonzero⟩ := Function.ne_iff.mp nz
  let g : Form5 →ₗ[ℚ] ℚ := (LinearMap.proj l).comp ((lowerCubic (f G)).comp (contract (T x)))
  refine ⟨g,nonzero,(card_le_card ?_).trans (detected_cap ho hu hn rules ht hG x)⟩
  intro A ha
  obtain ⟨hA,test⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hA,fun eq => test (congrFun eq l)⟩

theorem silent_floor (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (rules : NormalRules b f) (ht : PrivateLift b T) :
    5 ≤ ((nontrivialPeaks b).filter (SilentAt b f T)).card :=
  silent_count ho hu hn rules ht (support_floor ho hu hn)

assert_kernel_only silent_count
assert_kernel_only silent_floor
#print axioms Zakharov.Lattice.silent_floor
end Zakharov.Lattice
