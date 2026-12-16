import TetraStereo.Combinatorics.ThreeBound
import TetraStereo.Combinatorics.ThreeLayerTight
import TetraStereo.Combinatorics.ThreeLayerRank

/-! # Confinement of quartic relations to three maximal supports -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable [Fact p.Prime] [NeZero n] {κ : Type} [Fintype κ] {z : κ → Fin 5 → ℤ}

theorem three_117 (ho : HollowImage b) (hv : Hollow p (cloud p b)) (hn : 117 ≤ n)
    (hf : Peak b F) (hg : Peak b G) (hh : Peak b H)
    (keep : ∀ x, Carried b (F ∪ G ∪ H) (z x))
    {w : Fin n ⊕ κ → ZMod p} (hw : Kills (marked (cloud p b) z) w 5)
    (i : Fin n) (hi : i ∉ F ∪ G ∪ H) : w (Sum.inl i) = 0 :=
  three_bound (d:=24) (fun {_} _ {_} h => three_quadratic_24 h)
    ho hv (by omega) (by omega) hf hg hh keep hw i hi

theorem three_113 (hp : 3 < p) (ho : HollowImage b) (hv : Hollow p (cloud p b)) (hn : 113 ≤ n)
    (hf : Peak b F) (hg : Peak b G) (hh : Peak b H)
    (keep : ∀ x, Carried b (F ∪ G ∪ H) (z x))
    {w : Fin n ⊕ κ → ZMod p} (hw : Kills (marked (cloud p b) z) w 5)
    (i : Fin n) (hi : i ∉ F ∪ G ∪ H) : w (Sum.inl i) = 0 :=
  three_bound (d:=20) (fun {_} _ {_} h => three_quadratic_20 h hp)
    ho hv (by omega) (by omega) hf hg hh keep hw i hi

assert_kernel_only three_117
assert_kernel_only three_113
#print axioms Zakharov.Lattice.three_113
end Zakharov.Lattice
