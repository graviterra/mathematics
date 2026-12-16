import TetraStereo.Combinatorics.ShortExactFourTetra
import TetraStereo.Combinatorics.ShortExactFourProject

/-!
# Four-dimensional terminal roots with one free coordinate

Twenty is a uniform bound at a single prime. The spatial projection
keeps the normalized tetrahedral coordinates on every nine-label face.
-/
namespace Zakharov.Transport.Four
open Finset Last Family Face Small Ten
open scoped Classical
variable {n q : ℕ} [Fact q.Prime] {Y : Fin n → Fin 4 → ZMod q}

theorem cuts (hq : 2^1048576 < q) (hy : EmptySimplexPacking.Hollow q Y)
    {A : Matrix (Fin (3+1)) (Fin n) ℤ} (hr : Root Y A)
    {b : Fin 3 → Row (Fin n)}
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i) :
    Cuts b := by
  intro r lim S v hv
  rw [← Last.through_four Fact.out hq _ (show 1+r ≤ 4 by clear hq; omega)]
  exact flat_prime (t:=3) (d:=1) hy hr.1 (small_cost_prime hq (by decide)) hr.2.2 gen S v hv

theorem fixed (hq : 2^1048576 < q) (hy : EmptySimplexPacking.Hollow q Y)
    {A : Matrix (Fin (3+1)) (Fin n) ℤ} (hr : Root Y A)
    {b : Fin 3 → Row (Fin n)}
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i)
    {P : Configuration (Fin n) 3} (pull : ∀ j, Generated P (fun _ => True) (b j))
    (bd : ∀ i j, (P i j).natAbs ≤ 4) :
    Cuts (fun j i => P i j) ∧ Root Y (chartRows P) := by
  have span := chart_span hr.1 gen pull
  have root : Root Y (chartRows P) := by
    refine ⟨⟨?_,fun _ => rfl,?_⟩,?_,fun j => ?_⟩
    · apply linearIndependent_iff_card_eq_finrank_span.mpr
      change Fintype.card (Fin (3+1)) = Module.finrank ℚ (integralRows (chartRows P))
      rw [← span]
      exact (finrank_span_eq_card hr.1.independent).symm
    · intro j i
      exact (bd i j).trans ((by decide +kernel : 4 ≤ Short.cap 126 0).trans
        (Short.box_mono le_rfl (Short.cost_mono (by decide : 0 < 126) (Nat.zero_le j.val))))
    · rintro ⟨w,pos,tot,all⟩
      exact hr.2.1 ⟨w,pos,tot,fun r h => all r (span.le h)⟩
    · apply saturated_affine_prime hr.1 (small_cost_prime hq (by decide)) hr.2.2
      rw [span]
      exact Submodule.subset_span ⟨j,rfl⟩
  refine ⟨cuts hq hy root (fun j => ?_),root⟩
  exact ⟨0,fun l => if l = j then 1 else 0,fun i => by simp [chartRows]⟩

private theorem small : model7.all (fun y => decide (∀ j, (y j).natAbs ≤ 4) &&
    decide (∀ j, (bary y j).natAbs ≤ 4)) = true := by decide +kernel

theorem forbid (hq : 2^1048576 < q) {Z : Fin 21 → Fin 4 → ZMod q}
    (hy : EmptySimplexPacking.Hollow q Z) {P : Configuration (Fin 21) 3}
    (mem : ∀ i, P i ∈ model7) (hc : Cuts (fun j i => P i j))
    (hr : Root Z (chartRows P)) : False := by
  refine contradiction21 (Y:=fun i => bary (P i)) hc ?_ ?_ (fun i => ⟨_,mem i,rfl⟩)
  · intro S v gen size a
    let e : Fin 9 ≃ ↥S := (finCongr size.symm).trans S.equivFin.symm
    let f : Fin 9 ↪ Fin 21 := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hi := ShortMinors.independent_mod (p:=q) _ _ hr.1.bound hr.1.independent
      ((Short.product 126 3).trans_lt (small_cost_prime hq (by decide)))
    have sub (j : Fin 3) : Generated (fun i k => v k (f i)) (fun _ => True)
        (fun i => chartRows P j.succ (f i)) := by
      obtain ⟨d,c,hd,u,hu⟩ := gen j
      exact ⟨d,c,hd,u,fun i _ => hu (f i) (e i).property⟩
    obtain ⟨_,_,_,he⟩ := flat_nine (t:=3) (d:=1) hq hy hr.1.one hi hr.2.2 f _ sub rfl
    have ha : Short.affine Z (fun i => bary (P i) a) := by
      apply saturated_affine_prime hr.1 (small_cost_prime hq (by decide)) hr.2.2
      cases a using Fin.cases with
      | zero =>
        apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
        refine ⟨Fin.cons 3 (fun _ => -1),?_⟩
        funext i
        simp [bary,Fin.sum_univ_succ,Matrix.row,chartRows,sum_apply,I,sub_eq_add_neg]
      | succ j => exact Submodule.subset_span ⟨j.succ,rfl⟩
    have total : ∑ i, bary (P (f i)) a = ∑ i ∈ S, bary (P i) a :=
      (Fintype.sum_equiv e _ (fun i => bary (P i.val) a) (fun i => rfl)).trans
        (sum_attach S (fun i => bary (P i) a))
    rw [← total]
    obtain ⟨c,u,hu⟩ := ha
    refine ⟨_,he (fun i => bary (P (f i)) a) ⟨c,u,fun i => hu _⟩ (fun i => ?_)⟩
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp small _ (mem (f i)))).2 a).trans (by decide +kernel)
  · intro j
    refine ⟨1,0,one_ne_zero,Fin.cons 0 (fun k => if k = j then 1 else 0),fun i _ => ?_⟩
    simp [Fin.sum_univ_succ,bary,I]

theorem twenty (hq : 2^1048576 < q) (hy : EmptySimplexPacking.Hollow q Y)
    {A : Matrix (Fin (3+1)) (Fin n) ℤ} (hr : Root Y A) : n ≤ 20 := by
  by_contra! big
  obtain ⟨b,hb,ho,gen⟩ := saturation ⟨0,by clear hq; omega⟩ hr.1 hr.2.1
  have hg : Cuts b := cuts hq hy hr gen
  have many : 8 < #(univ.image (fun i l => b l i)) := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ 2 (fun z _ => by
      rw [← L_one]
      exact hg (r:=0) (by decide) _ (fun _ _ => 0) (fun j =>
        ⟨1,z j,one_ne_zero,0,fun i hi => by simpa using congrFun (mem_filter.mp hi).2 j⟩))
    rw [card_univ,Fintype.card_fin] at le
    clear hq
    omega
  rcases Slice.Spatial.Grid.solid b hb ho many with proj|covered
  · have le := project_bound hb hg proj (by rw [three_exact]; clear hq; omega) big
    rw [three_exact] at le
    clear hq
    omega
  obtain ⟨rfl,P,mem,pull⟩ := cover hg big covered
  obtain ⟨hc,root⟩ := fixed hq hy hr gen pull (fun i => of_decide_eq_true
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp small _ (mem i))).1)
  exact forbid hq hy mem hc root

assert_kernel_only cuts
assert_kernel_only fixed
assert_kernel_only forbid
assert_kernel_only twenty
#print axioms Zakharov.Transport.Four.twenty
end Zakharov.Transport.Four
