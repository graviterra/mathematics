import TetraStereo.Combinatorics.ShortExactLayerRank
import TetraStereo.Combinatorics.ShortExactEighteen
import TetraStereo.Combinatorics.ShortExactFour

/-! # Twenty-one labels force all three transverse directions -/
namespace Zakharov.Transport.Trio
open Finset Last Specialize.Triple EmptySimplexPacking
variable {m p q : ℕ} {K : Type} [Field K] [Finite K] [Fact p.Prime] [Fact q.Prime]
    [Algebra (ZMod p) K] {B : Configuration (Fin m) 2} {k : Fin 3}
    {X : Fin m → E K} {Y : Fin m → E (ZMod q)}

theorem full_side (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126)
    (hx : Readout p (point (reduce p B) X)) (hy : Hollow q (point (reduce q B) Y))
    (tr : RowsTransfer (point (reduce p B) X) (point (reduce q B) Y))
    (big : 21 ≤ (side B k).card) : Full (reduce p B) X (side B k) := by
  by_contra no
  let S := side B k
  let e : Fin S.card ↪ Fin m := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i) : e i ∈ side B k := (S.equivFin.symm i).property
  have onto (j) (hj : j ∈ side B k) : ∃ i, e i = j :=
    ⟨S.equivFin ⟨j,hj⟩,by simp [e]⟩
  have size : S.card ≤ 126 := (card_le_univ S).trans (by simpa using hi)
  obtain ⟨t,ht,A,hr⟩ := local_root hp (le_trans (by decide : 2 ≤ 21) big) size (hx.restrict e)
  have le := full_rank hp no e he onto ht hr
  obtain ⟨Z,hz,h⟩ := cut e he hy
  have root : Root Z A := ⟨hr.1,hr.2.1,fun j =>
    h.affine (f:=id) (tr _ e _ (short_row_bound hr.1 ht j) (hr.2.2 j))⟩
  rcases le.eq_or_lt with rfl|low
  · exact Nat.not_lt.mpr (Four.twenty hq hz root) big
  · exact Nat.not_lt.mpr (planar_eighteen hq hz root (Nat.le_of_lt_succ low))
      (le_trans (by decide : 19 ≤ 21) big)

assert_kernel_only full_side
#print axioms Zakharov.Transport.Trio.full_side
end Zakharov.Transport.Trio
