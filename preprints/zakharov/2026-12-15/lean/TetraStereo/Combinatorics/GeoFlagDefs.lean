import TetraStereo.Combinatorics.GeoClassPlaneData

/-! # Separation of the parent direction on two external patches -/
namespace Zakharov.Family
open Finset Filter Specialize.Triple
variable {d n : ℕ}

def FlagSeparated (f : Family (d+3) n) (b : Fin d → Row (Fin n))
    (S : Fin 4 → Support (Fin n)) (P : Support (Fin n)) (z : Row (Fin n))
    (T U : Fin 4 → Row (Fin n)) :=
  ∀ᶠ j in (u : Filter ℕ), ¬∃ W : Fin n → ZMod (f.p j),
    (∃ (c : ZMod (f.p j)) (a : Fin (d+3) → ZMod (f.p j)),
      ∀ i, W i = c + ∑ k, a k * f.X j i k) ∧
    (∀ i, P i → W i = z i) ∧
    (∀ g : Fin 4, g < 2 → Mix (layers b) (S g)
      (fun i => (T g i : ZMod (f.p j))) (fun i => (U g i : ZMod (f.p j))) W)

end Zakharov.Family
