import TetraStereo.Combinatorics.ShortExactSideChart
import TetraStereo.Combinatorics.ShortExactCapsMidpoint

/-!
# Sharp planar terminal bound in dimension four

The three saturated-side congruences exclude nineteen. This applies
to every rank-at-most-two terminal test, and hence to any weak side.
-/
namespace Zakharov.Transport
open Finset Last Family Family.Plane
variable {n t q : ℕ} [Fact q.Prime]

theorem triangle_masses (hq : 2^1048576 < q) {x y : Row (Fin n)}
    (small : ∀ a b, pop x y a b ≤ 4) {Z : Fin n → Fin 2 → ZMod q}
    (hy : EmptySimplexPacking.Hollow q (Plane.point (reduce q (sheet x y)) Z)) :
    Counts.Triangle (pop x y 0 0) (pop x y 2 0) (pop x y 0 2)
      (pop x y 1 1) (pop x y 0 1) (pop x y 1 0) := by
  refine ⟨small _ _,small _ _,small _ _,small _ _,small _ _,small _ _,?_,?_,?_⟩
  · simpa only [sheet_pop] using midpoint hq hy ![2,0,0] ![1,1,0] ![0,2,0]
      (by decide) (by decide)
  · simpa only [sheet_pop] using midpoint hq hy ![0,2,0] ![0,1,0] ![0,0,0]
      (by decide) (by decide)
  · simpa only [sheet_pop] using midpoint hq hy ![0,0,0] ![1,0,0] ![2,0,0]
      (by decide) (by decide)

theorem planar_eighteen (hq : 2^1048576 < q) {Y : Fin n → Fin 4 → ZMod q}
    (hy : EmptySimplexPacking.Hollow q Y) {A : Matrix (Fin (t+1)) (Fin n) ℤ}
    (hr : Root Y A) (low : t ≤ 2) : n ≤ 18 := by
  by_contra! big
  obtain ⟨x,y,tri,small,Z,hz⟩ := side_triangle hq big hy hr low
  apply big.not_ge
  exact tri.total ▸ Counts.triangle (triangle_masses hq small hz)

namespace Trio
open Specialize.Triple Short
variable {m p : ℕ} {K : Type} [Field K] {B : Configuration (Fin m) 2} {k : Fin 3}
    [Fact p.Prime] [Algebra (ZMod p) K] {X : Fin m → E K} {Y : Fin m → E (ZMod q)}

theorem weak_eighteen (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126)
    (hx : Readout p (point (reduce p B) X)) (hy : EmptySimplexPacking.Hollow q (point (reduce q B) Y))
    (tr : RowsTransfer (point (reduce p B) X) (point (reduce q B) Y))
    (no : ¬ Strong (reduce p B) X (side B k)) : (side B k).card ≤ 18 := by
  by_contra! big
  let S := side B k
  let e : Fin S.card ↪ Fin m := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i) : e i ∈ side B k := (S.equivFin.symm i).property
  have onto (j) (hj : j ∈ side B k) : ∃ i, e i = j :=
    ⟨S.equivFin ⟨j,hj⟩,by simp [e]⟩
  have size : S.card ≤ 126 := (card_le_univ S).trans (by simpa using hi)
  obtain ⟨t,ht,A,hr⟩ := local_root hp (by unfold S; omega) size (hx.restrict e)
  have le := weak_rank hp no e he onto ht hr
  obtain ⟨Z,hz,h⟩ := cut e he hy
  have aff (j) : Short.affine Z (A.row j) :=
    h.affine (f:=id) (tr _ e _ (short_row_bound hr.1 ht j) (hr.2.2 j))
  exact big.not_ge (planar_eighteen hq hz ⟨hr.1,hr.2.1,aff⟩ le)

assert_kernel_only weak_eighteen
#print axioms Zakharov.Transport.Trio.weak_eighteen
end Trio
assert_kernel_only triangle_masses
assert_kernel_only planar_eighteen
#print axioms Zakharov.Transport.planar_eighteen
end Zakharov.Transport
