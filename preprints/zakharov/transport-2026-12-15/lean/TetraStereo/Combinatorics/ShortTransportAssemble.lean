import TetraStereo.Combinatorics.ShortTransportPair

/-!
# Assembling tests over an extension field

Adapt the rank descent of ShortBuild to a field of positive
characteristic and a supply of rows on all nontrivial restrictions.
The minor bound is needed only for the integer rows.
-/
namespace Zakharov.Transport
open Short ShortMinors ShortDimension
open scoped Classical

variable {p : ℕ} {K : Type} [Field K] [CharP K p]
  {ι : Type} [Fintype ι] [Nontrivial ι]

omit [Nontrivial ι] in
private theorem keep_rank {n t : ℕ} {A : Matrix (Fin (t+1)) ι ℤ}
    (hn : 0 < n) (hp : cost n 6 < p) (ht : t ≤ 6) (h : Rows n A) :
    LinearIndependent K (A.map (Int.castRingHom K)).row := by
  obtain ⟨c,_,hc⟩ := exists_minor _ h.independent
  apply independent_of_minor _ c
  have e (F : Type) [Field F] : ((A.submatrix id c).det : F) =
      ((A.map (Int.castRingHom F)).submatrix id c).det := (Int.castRingHom F).map_det _
  rw [← e]
  rw [← e] at hc
  intro he
  have bound := (h.minors c).trans_lt ((cost_mono hn ht).trans_lt hp)
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((CharP.intCast_eq_zero_iff K p _).mp he) (by simpa using bound)
  exact hc (by rw [hz,Int.cast_zero])

theorem assemble_of_cost {n : ℕ} (hn : 0 < n) (hp : cost n 6 < p)
    (X : ι → Fin 5 → K) (inj : Function.Injective X)
    (supply : ∀ {J : Type} [Fintype J] [Nontrivial J] (f : J ↪ ι),
      improves n (affine (X ∘ f))) :
    ∃ T : Tree n 5 ι, T.fits X := by
  have build (k : ℕ) {J : Type} [Fintype J] [Nontrivial J] (f : J ↪ ι)
      (hk : dim (X ∘ f) ≤ k+1) (small : k ≤ 5) : ∃ T : Tree n k J, T.fits (X ∘ f) := by
    induction k generalizing J with
    | zero =>
      have h := two_le (X ∘ f) (inj.comp f.injective)
      omega
    | succ k ih =>
      have ht : Short.test n (k+1) (affine (X ∘ f)) := by
        apply construct (affine_one _) (supply f)
        intro A ha hf
        have hi := keep_rank (K:=K) hn hp (by omega : k+1+1 ≤ 6) ha
        have bound := (row_count A (X ∘ f) hi hf).trans hk
        rw [Fintype.card_fin] at bound
        omega
      obtain ⟨t,le,A,ha,hf,stop⟩ := ht
      have hi := keep_rank (K:=K) hn hp (by omega) ha
      have sub (S : Subtype (child A)) : ∃ U : Tree n k ↥S.val,
          U.fits (fun j => X (f j.val)) := by
        letI : Nontrivial ↥S.val := S.property.1
        let g : ↥S.val ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
        have hdrop := drop A (X ∘ f) g hi hf (child_drop ha stop S)
        apply ih (g.trans f) _ (by omega)
        change dim ((X ∘ f) ∘ g) ≤ k+1
        omega
      choose below hbelow using sub
      refine ⟨.node A le ha stop below,?_⟩
      rw [Tree.fits]
      exact ⟨hf,hbelow⟩
  exact build 5 (Function.Embedding.refl ι) (dim_le X) le_rfl

theorem assemble (hp : 2^1048576 < p) (X : ι → Fin 5 → K) (inj : Function.Injective X)
    (supply : ∀ {J : Type} [Fintype J] [Nontrivial J] (f : J ↪ ι),
      improves 126 (affine (X ∘ f))) :
    ∃ T : Tree 126 5 ι, T.fits X :=
  assemble_of_cost (by decide) (Last.cost_lt (d:=4) le_rfl hp) X inj supply

assert_kernel_only assemble_of_cost
assert_kernel_only assemble
#print axioms Zakharov.Transport.assemble
end Zakharov.Transport
