import TetraStereo.Combinatorics.ShortExactLayerChart

/-!
# A transverse reading on each layer

Apply the same bounded terminal test on both fields. Its rank on
nine labels excludes the possibility that every local transverse
direction is a multiple of the binary direction.
-/
namespace Zakharov.Transport.Trio
open Finset Last Specialize.Triple EmptySimplexPacking
variable {m n p q : ℕ} {K : Type} [Field K] [Fact p.Prime] [Fact q.Prime]
    [Algebra (ZMod p) K] {B : Configuration (Fin m) 2} {k : Fin 3}
    {X : Fin m → E K} {Y : Fin m → E (ZMod q)} {R : Row (Fin m)}

theorem layer_on (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126)
    (hx : Readout p (point (reduce p B) X)) (hy : Hollow q (point (reduce q B) Y))
    (tr : RowsTransfer (point (reduce p B) X) (point (reduce q B) Y))
    (e : Fin n ↪ Fin m) (he : ∀ i, e i ∈ side B k)
    (onto : ∀ j ∈ side B k, ∃ i, e i = j)
    (aff : Short.affine (point (reduce q B) Y ∘ e) (R ∘ e))
    {i j : Fin n} (h₀ : R (e i) = 0) (h₁ : R (e j) = 1)
    {d : E K} (nd : d ≠ 0) {b c : K}
    (eq : ∀ u, (R (e u) : K) = c + b * (along B k (e u) : K) + test d (X (e u)))
    (a : ℤ) (nine : 9 ≤ ((side B k).filter (fun i => R i = a)).card) :
    ∃ x, Indep d x ∧ On (reduce p B) X ((side B k).filter (fun i => R i = a)) x := by
  let S := (side B k).filter (fun i => R i = a)
  let g : Fin S.card ↪ Fin m := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hg (u) : g u ∈ S := (S.equivFin.symm u).property
  choose l hl using fun u => onto _ (mem_filter.mp (hg u)).1
  let f : Fin S.card ↪ Fin n := ⟨l,fun u v huv =>
    g.injective (by rw [← hl u,← hl v,huv])⟩
  have hf (u) : R (e (f u)) = a := (congrArg R (hl u)).trans (mem_filter.mp (hg u)).2
  have surj (j) (hj : j ∈ S) : ∃ u, (e ∘ f) u = j :=
    ⟨S.equivFin ⟨j,hj⟩,(hl _).trans (by simp [g])⟩
  have size : S.card ≤ 126 := (card_le_univ S).trans (by simpa using hi)
  obtain ⟨t,ht,A,hr⟩ := local_root hp (le_trans (by decide : 2 ≤ 9) nine) size
    (hx.restrict (f.trans e))
  obtain ⟨Z,hz,incl⟩ := cut e he hy
  have root : Root (Z ∘ f) A := ⟨hr.1,hr.2.1,fun r => incl.affine (f:=f)
    (tr _ (f.trans e) _ (short_row_bound hr.1 ht r) (hr.2.2 r))⟩
  have high := layer_high hq nine hz (incl.affine (f:=id) aff)
    (i:=i) (j:=j) h₀ h₁ f (a:=a) hf root
  refine layer_direction hp (e ∘ f) (fun u => he (f u)) surj ht high hr nd
    (c:=(a:K)-c) (b:=-b) (fun u => ?_)
  have hu := eq (f u)
  rw [hf] at hu
  simp only [Function.comp_apply]
  linear_combination -hu

assert_kernel_only layer_on
end Zakharov.Transport.Trio
