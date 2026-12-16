import TetraStereo.Combinatorics.ShortTransportPair

/-!
# Prime-field realizations from global affine readings

A reading that is affine on the entire label set can be centered at one
label without changing its sum on a list of length p. The centered matrix
has rank at most five over the extension field and hence over the prime
field. Using a basis gives a single configuration for all lists.
-/
namespace Zakharov.Transport
open Finset Submodule

variable {ι K : Type} [Field K]

def Global (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (X : ι → Fin 5 → K) : Prop :=
  ∀ f : Fin p → ι, (∃ i j, f i ≠ f j) → ∃ r : ι → ZMod p,
    (∃ c : K, ∃ u : Fin 5 → K, ∀ i, algebraMap (ZMod p) K (r i) =
      c + ∑ j, u j * X i j) ∧ ∑ i, r (f i) ≠ 0

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Fintype ι]

private theorem rank_le {I : Type} [Fintype I] (A : Matrix I ι (ZMod p))
    (h : (A.map (algebraMap (ZMod p) K)).rank ≤ 5) : A.rank ≤ 5 := by
  let φ := algebraMap (ZMod p) K
  refine le_trans ?_ h
  rw [← ShortDet.minor_iff]
  obtain ⟨f,hf,g,hg,ne⟩ := (ShortDet.minor_iff (m := A.rank) A).mpr le_rfl
  refine ⟨f,hf,g,hg,?_⟩
  have he : ((A.map φ).submatrix f g).det = φ (A.submatrix f g).det :=
    (φ.map_det _).symm
  exact he.symm ▸ (map_ne_zero_iff _ φ.injective).mpr ne

private theorem coordinates {I : Type} [Fintype I] (A : Matrix I ι (ZMod p)) (h : A.rank ≤ 5) :
    ∃ Y : ι → Fin 5 → ZMod p, ∀ r, ∃ u : Fin 5 → ZMod p, ∀ i, A r i = ∑ j, u j * Y i j := by
  classical
  let S := span (ZMod p) (Set.range A.row)
  rw [Matrix.rank_eq_finrank_span_row] at h
  let B := Module.finBasis (ZMod p) S
  let e := Fin.castLEEmb h
  let y : Fin 5 → S := Function.extend e B (fun _ => 0)
  have hs : span (ZMod p) (Set.range B) ≤ span (ZMod p) (Set.range y) := by
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,e.injective.extend_apply _ _ _⟩
  rw [B.span_eq] at hs
  refine ⟨fun i j => (y j).val i,fun r => ?_⟩
  let x : S := ⟨A.row r,subset_span ⟨r,rfl⟩⟩
  obtain ⟨u,hu⟩ := (mem_span_range_iff_exists_fun (ZMod p)).mp
    (hs (show x ∈ (⊤ : Submodule (ZMod p) S) from trivial))
  refine ⟨u,fun i => ?_⟩
  simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul] using congrArg (fun z : S => z.val i) hu.symm

theorem of_global (X : ι → Fin 5 → K) (h : Global p X) :
    ∃ Y : ι → Fin 5 → ZMod p, EmptySimplexPacking.Hollow p Y := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl empty => exact ⟨0,fun f _ i => isEmptyElim (f i)⟩
  | inr inhabited =>
    let o := Classical.choice inhabited
    let R := {r : ι → ZMod p // ∃ c : K, ∃ u : Fin 5 → K, ∀ i,
      algebraMap (ZMod p) K (r i) = c + ∑ j, u j * X i j}
    choose c u hu using (fun r : R => r.property)
    let A : Matrix R ι (ZMod p) := Matrix.of fun r i => r.val i - r.val o
    let U : Matrix R (Fin 5) K := Matrix.of u
    let B : Matrix (Fin 5) ι K := Matrix.of fun j i => X i j - X o j
    have factor : A.map (algebraMap (ZMod p) K) = U * B := by
      ext r i
      simp only [A,Matrix.map_apply,Matrix.of_apply,map_sub,hu,add_sub_add_left_eq_sub,
        Matrix.mul_apply,U,B,mul_sub,sum_sub_distrib]
    have dim : A.rank ≤ 5 := by
      apply rank_le (K:=K)
      rw [factor]
      exact (Matrix.rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)
    obtain ⟨Y,hY⟩ := coordinates A dim
    refine ⟨Y,fun f hf i j => ?_⟩
    by_contra ne
    obtain ⟨r,hr,hn⟩ := h f ⟨i,j,ne⟩
    obtain ⟨v,hv⟩ := hY ⟨r,hr⟩
    have zero (k) : ∑ i, Y (f i) k = 0 := by simpa using congrFun hf k
    apply hn
    calc
      ∑ i, r (f i) = ∑ i, A ⟨r,hr⟩ (f i) := by simp [A,sum_sub_distrib,nsmul_eq_mul]
      _ = 0 := by simp_rw [hv]; rw [sum_comm]; simp [← mul_sum,zero]

assert_kernel_only of_global
end Zakharov.Transport
