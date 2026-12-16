import TetraStereo.Combinatorics.ShortExactFour
import TetraStereo.Combinatorics.GeoActualSite

/-!
# Necessary cut rules for every small spatial lift

The ticket bound uses the dimension of the cut. A saturated nine-point
level has a common triple giving its first moments in all coordinates.
-/
namespace Zakharov.Transport.Four
open Finset Last Family
open scoped Classical
variable {n : ℕ}

variable {q : ℕ} [Fact q.Prime] {Y : Fin n → Fin 4 → ZMod q}
theorem to_cut_rules (hq : 2^1048576 < q) (hy : EmptySimplexPacking.Hollow q Y)
    {A : Matrix (Fin (3+1)) (Fin n) ℤ} (hr : Root Y A)
    {b : Fin 3 → Row (Fin n)}
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i)
    {P : Configuration (Fin n) 3} (pull : ∀ j, Generated P (fun _ => True) (b j))
    (bd : ∀ i j, (P i j).natAbs ≤ 6) :
    CutRules P := by
  have span := chart_span hr.1 gen pull
  have root : Root Y (chartRows P) := by
    refine ⟨⟨?_,fun _ => rfl,?_⟩,?_,fun j => ?_⟩
    · apply linearIndependent_iff_card_eq_finrank_span.mpr
      change Fintype.card (Fin (3+1)) = Module.finrank ℚ (integralRows (chartRows P))
      rw [← span]
      exact (finrank_span_eq_card hr.1.independent).symm
    · intro j i
      exact (bd i j).trans ((by decide +kernel : 6 ≤ Short.cap 126 0).trans
        (Short.box_mono le_rfl (Short.cost_mono (by decide : 0 < 126) (Nat.zero_le j.val))))
    · rintro ⟨w,pos,tot,all⟩
      exact hr.2.1 ⟨w,pos,tot,fun r h => all r (span.le h)⟩
    · apply saturated_affine_prime hr.1 (small_cost_prime hq (by decide)) hr.2.2
      rw [span]
      exact Submodule.subset_span ⟨j,rfl⟩
  have hc : Cuts (fun j i => P i j) := cuts (b:=fun j i => P i j) hq hy root (fun j => (show ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i,
      chartRows P j.succ i = c + ∑ l, a l * P i l from
      ⟨0,fun l => if l = j then 1 else 0,fun i => by simp [chartRows]⟩))
  constructor
  · intro t ht
    have r := Cuts.flat (b:=b) (cuts hq hy hr gen) ht pull
    have h2 : t.d ≤ 2 := (of_decide_eq_true ht).2
    rcases (show t.d = 0 ∨ t.d = 1 ∨ t.d = 2 by omega) with hd|hd|hd
    · rw [hd] at r
      simpa [FourCover.cap,hd] using r.trans L_one.le
    · rw [hd] at r
      simpa [FourCover.cap,hd] using r.trans L_two.le
    · rw [hd] at r
      simpa [FourCover.cap,hd] using r.trans three_exact.le
  intro a c S away
  by_cases h : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨k,hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! hall
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := away
    apply hj
    simpa [hall] using (mem_filter.mp hi).2
  let v := fun l i => P i (k.succAbove l)
  have eq (i) (hi : i ∈ S) : ∑ j, a j * P i j = c := (mem_filter.mp hi).2
  have gen' (j : Fin 3) : Generated (fun i l => v l i) (fun i => i ∈ S) (fun i => P i j) :=
    cut (v:=fun j i => P i j) (a:=a) eq hk (raw j S)
  refine ⟨(hc le_rfl S v gen').trans three_exact.le,?_⟩
  intro size j
  let e : Fin 9 ≃ ↥S := (finCongr size.symm).trans S.equivFin.symm
  let f : Fin 9 ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hi := ShortMinors.independent_mod (p:=q) _ _ root.1.bound root.1.independent
    ((Short.product 126 3).trans_lt (small_cost_prime hq (by decide)))
  have sub (j : Fin 3) : Generated (fun i k => v k (f i)) (fun _ => True)
      (fun i => chartRows P j.succ (f i)) := by
    obtain ⟨d,c,hd,u,hu⟩ := gen' j
    exact ⟨d,c,hd,u,fun i _ => hu (f i) (e i).property⟩
  obtain ⟨_,_,_,he⟩ := flat_nine (t:=3) (d:=1) hq hy root.1.one hi root.2.2 f _ sub rfl
  have total : ∑ i, P (f i) j = ∑ i ∈ S, P i j :=
    (Fintype.sum_equiv e _ (fun i => P i.val j) (fun i => rfl)).trans
      (sum_attach S (fun i => P i j))
  rw [← total]
  obtain ⟨c',u,hu⟩ := root.2.2 j.succ
  exact ⟨_,he (fun i => P (f i) j) ⟨c',u,fun i => hu _⟩
    (fun i => (bd (f i) j).trans (by decide +kernel))⟩

assert_kernel_only to_cut_rules
end Zakharov.Transport.Four
