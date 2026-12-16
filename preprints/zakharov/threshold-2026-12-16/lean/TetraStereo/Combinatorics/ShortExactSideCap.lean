import TetraStereo.Combinatorics.ShortExactSide

/-!
# Nineteen labels at most on a weak side

Cut the same side in the auxiliary prime. It is hollow in four
dimensions with all the short readings supplied by the local array.
At twenty labels the short root has at least three directions.
-/
namespace Zakharov.Transport.Trio
open Finset Specialize.Triple ShortDimension Last Short EmptySimplexPacking
variable {m n p q : ℕ} {K : Type} [Field K] {B : Configuration (Fin m) 2} {k : Fin 3}
  [Fact q.Prime] {Y : Fin m → E (ZMod q)}

theorem cut (e : Fin n ↪ Fin m) (he : ∀ i, e i ∈ side B k)
    (hy : Hollow q (point (reduce q B) Y)) :
    ∃ Z : Fin n → Fin 4 → ZMod q, Hollow q Z ∧ Carries (point (reduce q B) Y ∘ e) Z := by
  let Z (i) := Fin.cons (α:=fun _ : Fin 4 => ZMod q) (along B k (e i) : ZMod q) (Y (e i))
  have h : Carries (point (reduce q B) Y ∘ e) Z := by
    rintro _ ⟨⟨a,u⟩,rfl⟩
    let x (l : Fin 3) := u (Fin.natAdd 2 l)
    let v (l : Fin 2) := u (Fin.castAdd 3 l)
    obtain ⟨c,b,eq⟩ := along_affine e he v
    refine ⟨(a+c,Fin.cons b x),?_⟩
    funext i
    change a + c + (∑ l : Fin 4, Fin.cons (α:=fun _ : Fin 4 => ZMod q) b x l * Z i l) = a + ∑ j, u j * point (reduce q B) Y (e i) j
    rw [Fin.sum_univ_succ,Fin.sum_univ_add (a:=2) (b:=3)]
    simp only [point,reduce,Z,Fin.cons_zero,Fin.cons_succ,Fin.append_left,
      Fin.append_right, map_intCast]
    change a + c + (b * _ + ∑ j, x j * Y (e i) j) =
      a + ((∑ j, v j * (B (e i) j : ZMod q)) + ∑ j, x j * Y (e i) j)
    rw [eq]
    ac_rfl
  exact ⟨Z,h.hollow hy,h⟩

variable [Fact p.Prime] [Algebra (ZMod p) K] {X : Fin m → E K}

theorem side_cap (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126)
    (hx : Readout p (point (reduce p B) X)) (hy : Hollow q (point (reduce q B) Y))
    (tr : RowsTransfer (point (reduce p B) X) (point (reduce q B) Y))
    (no : ¬ Strong (reduce p B) X (side B k)) : (side B k).card ≤ 19 := by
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
  have aff (j) : affine Z (A.row j) :=
    h.affine (f:=id) (tr _ e _ (short_row_bound hr.1 ht j) (hr.2.2 j))
  have ge := small_root_prime hq (three hq).le (two (p:=q)).le big hz hr.1 hr.2.1 aff
  omega

assert_kernel_only cut
assert_kernel_only side_cap
#print axioms Zakharov.Transport.Trio.side_cap
end Zakharov.Transport.Trio
