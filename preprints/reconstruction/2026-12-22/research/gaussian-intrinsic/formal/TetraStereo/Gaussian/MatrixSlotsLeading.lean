import TetraStereo.Gaussian.MatrixSlotsEvaluation

/-!
# Graviterra — the leading coefficient on the invariant span

Let the first row of a path vary over the least invariant arithmetic
label containing the solutions. A nonzero coefficient value acts onto
the solutions, so the image of the coefficient row contains every
permitted first row. Rank-nullity now makes the row injective modulo
the bottom label in precisely the required sense.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Fixed
open Hat Function ScalarTable ScalarTerms
open Residual

variable {S : Hat.System} {J L : Type} [Field L] {D : Old (Space S)}
  {R : Set (J ⊕ J → Space S)} {k : ℕ}
  {g : L →+* AddMonoid.End (Space S)} (A : Acts D g)
  {Q : Set (J → Space S)} (r : Relation D Q R) {x : L}
  {c : Fin (k+1) → L}

include A

lemma Acts.bottom_row (q : Guard D Q) (c : Fin (k+1) → L)
    {w : Rows k J → Space S} (h : w ∈ allRows Q k) : evaluate g c w ∈ Q := by
  have e : evaluate g c w = ∑ i, g (c i) ∘ row i w := by
    funext j
    rw [evaluate,weighted_at,Finset.sum_apply]
    rfl
  rw [e]
  exact q.sum _ (fun i => q.keep _ (A.has (c i)) (A.keep (c i)) _ (h i)) _

include r

lemma Acts.cover (ne : value c x ≠ 0) :
    solution R (g x) ⊆ evaluate g c '' path (span D (solution R (g x))) R k := by
  intro v hv
  have h := A.invariant r hv (value c x)⁻¹
  refine ⟨_,A.candidate r h k,?_⟩
  rw [eval_powers]
  funext j
  change (g (value c x) * g (value c x)⁻¹) (v j) = v j
  rw [← map_mul,mul_inv_cancel₀ ne,map_one]
  rfl

variable [Fintype J]

theorem Acts.leading (hc : ∀ i, Central (ambient S) (g (c i))) (ne : value c x ≠ 0)
    {w : Rows k J → Space S} (hw : w ∈ path (span D (solution R (g x))) R k)
    (he : evaluate g c w ∈ Q) : w ∈ allRows Q k := by
  let P := path (span D (solution R (g x))) R k
  let f := select (V := Space S) (fun j : J => ((0 : Fin (k+1)),j))
  have hP : Guard D P := r.paths (guarded _ _) k
  have m : Map D (evaluate g c : (Rows k J → Space S) →+ (J → Space S)) :=
    central_row (T := g ∘ c) hc (fun i j => (i,j))
  have le : Q ⊆ f '' P := by
    intro v hv
    exact ⟨_,A.candidate r (x := x) (A.bottom r hv) k,powers_zero g x k v⟩
  have big : f '' P ⊆ evaluate g c '' P :=
    Set.image_subset_iff.mpr fun _ hu => minimal (m.image hP) (A.cover r ne) hu.1
  have h := Compare.equal (ranks S) hP.arithmetic r.bottom.arithmetic
    (show (ambient S).alg.has (plot f) from select_has (ambient S).alg _)
    m.arithmetic le big
    (fun _ hp hz => A.bottom_row r.bottom c (r.small hp hz))
  exact r.small hw (h w hw he)

#print axioms Acts.bottom_row
#print axioms Acts.cover
#print axioms Acts.leading

end Graviterra.MatrixSlots.Fixed
