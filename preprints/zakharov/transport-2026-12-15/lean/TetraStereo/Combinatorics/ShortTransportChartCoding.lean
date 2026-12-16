import TetraStereo.Combinatorics.ShortTransportChartExchange

/-!
# Encoding a chart that is short on a large section

Use one field parameter per label and two extra parameters per label
outside the section. The two global triangle coordinates are integers
between zero and two.
-/
namespace Zakharov.Transport.Side
open Last Short EmptySimplexPacking Finset

variable {p n k : ℕ} [Fact p.Prime]

def Fits (p n k : ℕ) := ∃ X : Fin n → Fin 5 → ZMod p, Hollow p X ∧
  ∃ u : Fin k → ZMod p, ∀ i j, (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ X i j = (z : ZMod p)) ∨
    ∃ l, X i j = u l

private theorem code {r s : Row (Fin n)} (tri : Family.Plane.Triangle r s)
    (S : Finset (Fin n)) (b : Fin 3 → Fin n → ZMod p) (y : Fin n → ZMod p)
    (hb : ∀ i ∈ S, ∀ j : Fin 2, ∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ b (Fin.castSucc j) i = z)
    (hk : n + 2 * (n - S.card) ≤ k)
    (hx : Hollow p (fun i => ![(r i : ZMod p),(s i : ZMod p),b 0 i,b 1 i,y i])) :
    Fits p n k := by
  let I := Fin n ⊕ (Fin 2 × ↥(univ \ S : Finset (Fin n)))
  have hc : Fintype.card I ≤ k := by
    unfold I
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,Fintype.card_fin]
    exact hk
  let e := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hc)
  let v : I → ZMod p := Sum.elim y (fun x => b x.1.castSucc x.2.val)
  let u := Function.extend e v 0
  have mid (i) (j : Fin 2) :
      (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ b j.castSucc i = (z : ZMod p)) ∨
        ∃ l, b j.castSucc i = u l := by
    by_cases h : i ∈ S
    · exact .inl (hb i h j)
    · let z : I := Sum.inr (j,⟨i,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩)
      exact .inr ⟨e z,(e.injective.extend_apply v 0 z).symm⟩
  refine ⟨_,hx,u,fun i j => ?_⟩
  have small : 2 ≤ (2:ℕ)^2685 := by decide +kernel
  have := tri.1 i
  fin_cases j
  · exact .inl ⟨r i,(show (r i).natAbs ≤ 2 by omega).trans small,rfl⟩
  · exact .inl ⟨s i,(show (s i).natAbs ≤ 2 by omega).trans small,rfl⟩
  · exact mid i 0
  · exact mid i 1
  · exact .inr ⟨e (Sum.inl i),(e.injective.extend_apply v 0 (Sum.inl i)).symm⟩

theorem low (hp : 2^1048576 < p) (hn : Link.base < n) (hk : 5*n + 52 ≤ 3*k)
    {X : Fin n → Fin 5 → ZMod p} (hx : Hollow p X)
    {A : Matrix (Fin (2+1)) (Fin n) ℤ} (hr : Root X A) : Fits p n k := by
  obtain ⟨r,s,ha,hb,tri,large⟩ := large_side hp hn hx hr
  obtain ⟨Y,h0,hy⟩ := split hp hx ha hb tri
  let S := univ.filter fun i => r i = 0
  have big : 42 < n := lt_of_le_of_lt (le_max_left _ _) hn
  change 2*n ≤ 3*S.card + 27 at large
  let e := S.equivFin.symm
  have hside := cut_face hy S e (fun _ h => (mem_filter.mp h).2)
  obtain ⟨i,ir,is⟩ := tri.2.1
  obtain ⟨j,jr,js⟩ := tri.2.2.2
  have first : ∃ l, Y (e l).val 0 = 0 := by
    obtain ⟨l,hl⟩ := e.surjective ⟨i,mem_filter.mpr ⟨mem_univ _,ir⟩⟩
    exact ⟨l,by simp [h0,hl,is]⟩
  have second : ∃ l, Y (e l).val 0 = 2 := by
    obtain ⟨l,hl⟩ := e.surjective ⟨j,mem_filter.mpr ⟨mem_univ _,jr⟩⟩
    exact ⟨l,by simp [h0,hl,js]⟩
  obtain ⟨b,hb2,bound,y,back⟩ := two_rows hp (by omega) e Y hside first second
  have hS : S.card ≤ n := by simpa using card_le_univ S
  apply code tri S b (y 0) bound (by omega)
  intro g eq
  apply hy g
  have hY : ∑ q, Y (g q) = 0 := by
    apply back
    · intro l
      fin_cases l
      · simpa [sum_apply] using congrFun eq (2 : Fin 5)
      · simpa [sum_apply] using congrFun eq (3 : Fin 5)
      · simpa [sum_apply,hb2,h0] using congrFun eq (1 : Fin 5)
    · intro l
      fin_cases l
      simpa [sum_apply] using congrFun eq (4 : Fin 5)
  funext l
  cases l using Fin.cases with
  | zero => simpa [sum_apply] using congrFun eq (0 : Fin 5)
  | succ l => simpa [sum_apply] using congrFun hY l

assert_kernel_only low
end Zakharov.Transport.Side
