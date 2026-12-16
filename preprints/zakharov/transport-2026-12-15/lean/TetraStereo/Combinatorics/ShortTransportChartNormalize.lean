import TetraStereo.Combinatorics.ShortTransportChartCount

/-!
# Normalized modular charts above the product bound

Use a basis among the columns of the short rows to remove three
parameters from each free row. Then pivot the residual rows, removing
another three per row at full rank. At smaller rank use only the
independent rows. All steps preserve the hollow property.
-/
namespace Zakharov.Transport
open Last Short EmptySimplexPacking Finset

variable {p n : ℕ} [Fact p.Prime]

theorem normalized_base (hp : 2^1048576 < p) (hn : Link.base < n) (hw : n ≤ weak p 5) :
    ∃ X : Fin n → Fin 5 → ZMod p, Hollow p X ∧
      ∃ u : Fin (3*(n-6)) → ZMod p, ∀ i j,
        (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ X i j = (z : ZMod p)) ∨ ∃ k, X i j = u k := by
  obtain ⟨B,Z,one,hi,hb,hx⟩ := chart_rows hp hn hw
  obtain ⟨b,inj,V,unit,_,keep⟩ := pivots p _ hi
  let T (j : Fin 3) (i : Fin n) := Z i j - ∑ k, Z (b k) j * V k i
  have vanish (j k) : T j (b k) = 0 := by
    simp [T,unit]
  obtain ⟨I,fi,de,a,ha,c,hc,U,eye,common,back⟩ := residual p T
  have big : 42 < n := lt_of_le_of_lt (le_max_left _ _) hn
  obtain ⟨u,hu⟩ := count_free (by omega) b inj a ha c hc U eye
    (fun i j => common i (b j) (fun l => vanish l j))
  let X (i : Fin n) := Fin.append (fun j => (coords B i j : ZMod p))
    (fun j : Fin 3 => Function.extend a U 0 j i)
  refine ⟨X,?_,u,?_⟩
  · intro g hz s t
    apply hx g _ s t
    have hB (j : Fin 2) : ∑ q, (coords B (g q) j : ZMod p) = 0 := by
      simpa [X,sum_apply] using congrFun hz (Fin.castAdd 3 j)
    have hV : ∀ k, ∑ q, V k (g q) = 0 := by
      apply (keep g).mpr
      intro k
      cases k using Fin.cases with
      | zero => simp [Matrix.row,one,nsmul_eq_mul]
      | succ j => exact hB j
    have hT : ∀ j, ∑ q, T j (g q) = 0 := by
      apply back g
      intro j
      simpa [X,sum_apply,ha.extend_apply] using congrFun hz (Fin.natAdd 2 (a j))
    have hZ (j : Fin 3) : ∑ q, Z (g q) j = 0 := by
      have h := hT j
      simp only [T,sum_sub_distrib] at h
      rw [sum_comm] at h
      simpa [← mul_sum,hV] using h
    funext j
    cases j using Fin.addCases with
    | left j => simpa [sum_apply] using hB j
    | right j => simpa [sum_apply] using hZ j
  · intro i j
    change Fin (2+3) at j
    cases j using Fin.addCases (m:=2) (n:=3) with
    | left j => exact .inl ⟨coords B i j,hb i j,by simp [X]⟩
    | right j =>
      rcases hu i j with h|h|h
      · exact .inl ⟨0,by decide +kernel,by simp [X,h]⟩
      · exact .inl ⟨1,by decide +kernel,by simp [X,h]⟩
      · exact .inr (by simpa [X] using h)

/-- Sizes up to 51 require at most 3·45 free entries. At sizes 52 and
53 the third short coordinate leaves at most 2·53 free entries. -/
theorem normalized_135 (hp : 2^1048576 < p) (hn : Link.base < n) (hw : n ≤ weak p 5)
    (hi : n ≤ 53) :
    ∃ X : Fin n → Fin 5 → ZMod p, Hollow p X ∧
      ∃ u : Fin 135 → ZMod p, ∀ i j,
        (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ X i j = (z : ZMod p)) ∨ ∃ k, X i j = u k := by
  by_cases small : n ≤ 51
  · obtain ⟨X,hX,v,hv⟩ := normalized_base hp hn hw
    let e := Fin.castLEEmb (show 3*(n-6) ≤ 135 by omega)
    refine ⟨X,hX,Function.extend e v 0,fun i j => ?_⟩
    rcases hv i j with h|⟨k,h⟩
    · exact .inl h
    · exact .inr ⟨e k,h.trans (e.injective.extend_apply v 0 k).symm⟩
  · obtain ⟨B,Z,hb,hZ⟩ := chart_three hp hn hw (by omega)
    have hc : Fintype.card (Fin n × Fin 2) ≤ 135 := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      omega
    let e := (Fintype.equivFin (Fin n × Fin 2)).toEmbedding.trans (Fin.castLEEmb hc)
    let v : Fin n × Fin 2 → ZMod p := fun x => Z x.1 x.2
    refine ⟨_,hZ,Function.extend e v 0,fun i j => ?_⟩
    change Fin (3+2) at j
    cases j using Fin.addCases (m:=3) (n:=2) with
    | left j => exact .inl ⟨B i j,hb i j,by simp⟩
    | right j =>
      right
      refine ⟨e (i,j),?_⟩
      simp [e.injective.extend_apply,v]

theorem normalized (hp : 2^1048576 < p) (hn : L 5 < n) (hw : n ≤ weak p 5) :
    ∃ X : Fin n → Fin 5 → ZMod p, Hollow p X ∧
      ∃ u : Fin (3*(n-6)) → ZMod p, ∀ i j,
        (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ X i j = (z : ZMod p)) ∨ ∃ k, X i j = u k :=
  normalized_base hp ((max_le edel (dimension_step 4)).trans_lt hn) hw

assert_kernel_only normalized_base
assert_kernel_only normalized_135
assert_kernel_only normalized
#print axioms Zakharov.Transport.normalized_base
end Zakharov.Transport
