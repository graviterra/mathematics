import TetraStereo.Combinatorics.SpatCharts

/-! Five horizontal layouts and their required interior sites. -/
namespace Zakharov.Slice.Spatial
open Family

def layouts : List (List (ℤ × ℤ) × List (ℤ × ℤ)) :=
  [(charts[0]!,[]),
   (charts[1]!.filter (· != (0,-2)),[(-1,0)]),
   (charts[1]!,[(-1,0),(0,-1)]),
   (charts[2]!,[(0,-1)]),
   (charts[3]!,[(0,-1),(2,0)])]

def ChartTest :=
  ∀ {m : ℕ} (b : Fin 3 → Row (Fin m)), Full b → HollowImage b →
    8 < (Finset.univ.image (fun i l => b l i)).card →
    ∀ s e, (s,e) ∈ layouts → (∀ i, (b 0 i,b 1 i) ∈ s) →
    Interior b 0 0 → Interior b 1 0 → Interior b 0 1 →
    (∀ p ∈ e, Interior b p.1 p.2) → solved b

end Zakharov.Slice.Spatial
