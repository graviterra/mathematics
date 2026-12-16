import TetraStereo.Combinatorics.SilentFlat
import TetraStereo.Combinatorics.ActiveSquare

/-! # High rank is impossible at the endpoint -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module


theorem high_excluded (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (rules : NormalRules b f)
    (pos : ∀ F ∈ nontrivialPeaks b, ∀ i, 0 ≤ valueAt (fun l => b l i) (f F)) :
    normalRank f (nontrivialPeaks b) ≤ 4 := by
  by_contra! rank
  obtain ⟨T,ht⟩ := common_lift ho hu hn
  obtain ⟨F,q,w,a,hq,nz,small,rel⟩ := silent_relation ho hu hn rules pos ht rank
  exact nz (square_escape hu hq small rel)

assert_kernel_only high_excluded
#print axioms Zakharov.Lattice.high_excluded
end Zakharov.Lattice
