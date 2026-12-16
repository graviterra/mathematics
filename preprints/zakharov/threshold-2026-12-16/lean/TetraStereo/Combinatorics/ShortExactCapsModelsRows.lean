import TetraStereo.Combinatorics.ShortExactCapsModelsFacet

/-!
# Keeping the original plane coordinates on a terminal lift

Any missing coordinate could be appended to the short test in the
source field. The enlarged test remains terminal, and its fourth
nonconstant row contradicts the forced direction.
-/
namespace Zakharov.Transport.Plane
open Finset Last Short EmptySimplexPacking

variable {m n p q : ℕ} {K : Type} [Field K]
    [Fact p.Prime] [Algebra (ZMod p) K] [Fact q.Prime]
    {P : Configuration (Fin m) 3} {S T : Finset (Fin m)}
    {X : Fin m → Fin 2 → K} {Y : Fin m → Fin 2 → ZMod q} {u : Fin 2 → K}

theorem Forced.plane_rows (hu : Forced (reduce p P) X T u) (nu : u ≠ 0) (sub : T ⊆ S)
    (hp : 2^1048576 < p) (face : InPlane P S)
    (e : Fin n → Fin m) (he : ∀ i, e i ∈ S) (onto : ∀ j ∈ S, ∃ i, e i = j)
    {A : Matrix (Fin (3+1)) (Fin n) ℤ} (hr : Root (point (reduce p P) X ∘ e) A)
    (bd : ∀ i j, (P i j).natAbs ≤ 4) (j : Fin 3) :
    (fun i => (P (e i) j : ℚ)) ∈ integralRows A := by
  by_contra out
  let r := fun i => P (e i) j
  have af : affine (point (reduce p P) X ∘ e) r :=
    ⟨0,fun k => if k = Fin.castAdd 2 j then 1 else 0,by simp [r,point,reduce]⟩
  have b (i) : (r i).natAbs ≤ cap 126 3 := (bd _ _).trans (by decide +kernel)
  obtain ⟨D,ind,one,sm,ff,prev,_⟩ := ShortExtend.append_last A (cap 126)
    (affine (point (reduce p P) X ∘ e)) r hr.1.independent out hr.1.one hr.1.small hr.2.2 b af
  have incl : integralRows A ≤ integralRows D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    refine Submodule.subset_span ⟨l.castSucc,?_⟩
    funext i
    exact congrArg (Int.cast (R:=ℚ)) (congrFun (prev l) i)
  have root : Root (point (reduce p P) X ∘ e) D := by
    refine ⟨⟨ind,one,sm⟩,?_,ff⟩
    rintro ⟨w,pos,tot,avg⟩
    exact hr.2.1 ⟨w,pos,tot,fun v hv => avg v (incl hv)⟩
  exact (by decide : ¬ 4 ≤ (3:ℕ)) (hu.plane_rank nu sub hp face e he onto (by decide) root)

theorem Forced.plane_root_rows (hu : Forced (reduce p P) X T u) (nu : u ≠ 0) (sub : T ⊆ S)
    (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126) (face : InPlane P S)
    (hx : Readout p (point (reduce p P) X)) (hy : Hollow q (point (reduce q P) Y))
    (tr : RowsTransfer (point (reduce p P) X) (point (reduce q P) Y))
    (big : 18 < S.card) (bd : ∀ i j, (P i j).natAbs ≤ 4) :
    ∃ Z : Fin S.card → Fin 4 → ZMod q, ∃ A : Matrix (Fin (3+1)) (Fin S.card) ℤ,
      Hollow q Z ∧ Root Z A ∧
      ∀ j, (fun i => (P (S.equivFin.symm i).val j : ℚ)) ∈ integralRows A := by
  let e : Fin S.card ↪ Fin m := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i) : e i ∈ S := (S.equivFin.symm i).property
  have onto (j) (hj : j ∈ S) : ∃ i, e i = j := ⟨S.equivFin ⟨j,hj⟩,by simp [e]⟩
  have size : S.card ≤ 126 := (card_le_univ S).trans (by simpa using hi)
  obtain ⟨t,ht,A,hr⟩ := local_root hp ((by decide : 2 ≤ 18).trans big.le) size (hx.restrict e)
  have le := hu.plane_rank nu sub hp face e he onto ht hr
  obtain ⟨Z,hz,h⟩ := face.cut e he hy
  have root : Root Z A := ⟨hr.1,hr.2.1,fun j =>
    h.affine (f:=id) (tr _ e _ (short_row_bound hr.1 ht j) (hr.2.2 j))⟩
  have eq : t = 3 := by
    by_contra ne
    exact big.not_ge (planar_eighteen hq hz root (by clear hp hq; omega))
  subst t
  exact ⟨Z,A,hz,root,hu.plane_rows nu sub hp face e he onto hr bd⟩

assert_kernel_only Forced.plane_rows
assert_kernel_only Forced.plane_root_rows
#print axioms Zakharov.Transport.Plane.Forced.plane_root_rows
end Zakharov.Transport.Plane
