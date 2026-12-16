import TetraStereo.Combinatorics.ShortExactCapsMidpoint

/-!
# Prescribing all three site coordinates without changing the terminal test

The shared rational span transfers terminality. Bounding the final
coordinates permits the use of the same short-root and flat lemmas.
-/
namespace Zakharov.Transport
open Short Last Finset Family EmptySimplexPacking
open scoped Classical

variable {p q m : ℕ} {K : Type} [Field K] [Fact p.Prime] [Algebra (ZMod p) K]
    {X : Fin m → Fin 5 → K} {P : Configuration (Fin m) 3}

theorem model_root (hp : 2^1048576 < p)
    {A : Matrix (Fin (3+1)) (Fin m) ℤ} (hr : Root X A)
    {b : Fin 3 → Row (Fin m)}
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i)
    (pull : ∀ j, Generated P (fun _ => True) (b j))
    (hb : ∀ i j, (P i j).natAbs ≤ 6) : Root X (chartRows P) := by
  have span := chart_span hr.1 gen pull
  refine ⟨⟨?_,fun _ => rfl,?_⟩,?_,fun j => ?_⟩
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin (3+1)) = Module.finrank ℚ (integralRows (chartRows P))
    rw [← span]
    exact (finrank_span_eq_card hr.1.independent).symm
  · intro j i
    exact (hb i j).trans ((by decide +kernel : 6 ≤ cap 126 0).trans
      (box_mono le_rfl (cost_mono (by decide : 0 < 126) (Nat.zero_le j.val))))
  · rintro ⟨w,pos,tot,all⟩
    exact hr.2.1 ⟨w,pos,tot,fun r h => all r (span.le h)⟩
  · apply saturated_extension hr.1 (small_cost_prime hp (by decide)) hr.2.2
    rw [span]
    exact Submodule.subset_span ⟨j,rfl⟩

theorem spatial_chart [Finite K] (hp : 2^1048576 < p)
    (hr : Root X (chartRows P)) :
    ∃ Z : Fin m → Fin 2 → K, Carries X (Plane.point (reduce p P) Z) ∧
      Carries (Plane.point (reduce p P) Z) X := by
  have hi := (root_prime_rows hp hr (by decide)).independent
  obtain ⟨Z,h⟩ := exact_chart (t:=3) (d:=2) X (fun j i => (P i j : K))
    (fun j => hr.2.2 j.succ) (fun c u e => by
      have zero := Fintype.linearIndependent_iff.mp hi (Fin.cons c u) (by
        funext i
        simpa [Fin.sum_univ_succ,sum_apply,Matrix.row,chartRows] using e i)
      exact ⟨zero 0,fun l => zero l.succ⟩)
  have eq : Plane.point (reduce p P) Z = fun i => Fin.append (fun j => (P i j : K)) (Z i) := by
    funext i
    simp only [Plane.point, reduce, map_intCast]
  exact ⟨Z,by rw [eq]; exact h⟩

variable [Fact q.Prime] {Y : Fin m → Fin 5 → ZMod q}

theorem model_flats (hq : 2^1048576 < q) (hy : Hollow q Y) (hr : Root Y (chartRows P)) :
    Flats (fun j i => P i j) := by
  intro r lim S v hv
  rw [← Last.through_four Fact.out hq _ (show 2+r ≤ 4 by clear hq; omega)]
  refine flat_prime (d:=2) (t:=3) hy hr.1 (small_cost_prime hq (by decide)) hr.2.2
    (b:=fun j i => P i j) ?_ S v hv
  intro j
  exact ⟨0,fun k => if k = j then 1 else 0,fun i => by simp [chartRows]⟩

theorem model_pop (hf : Flats (fun j i => P i j)) (a : Ten.Point) : Cover.pop P a ≤ 4 := by
  rw [← L_two]
  refine hf (r:=0) (by decide) _ (fun _ _ => 0) (fun j => ?_)
  exact ⟨1,a j,one_ne_zero,0,fun i hi => by simpa using congrFun (mem_filter.mp hi).2 j⟩

theorem joint_model [Finite K] (hp : 2^1048576 < p) (hq : 2^1048576 < q)
    (hx : Readout p X) (hy : Hollow q Y) (tr : RowsTransfer X Y)
    (hr : Root X (chartRows P)) :
    ∃ Z : Fin m → Fin 2 → K, ∃ W : Fin m → Fin 2 → ZMod q,
      Flats (fun j i => P i j) ∧ Readout p (Plane.point (reduce p P) Z) ∧
      Hollow q (Plane.point (reduce q P) W) ∧
      RowsTransfer (Plane.point (reduce p P) Z) (Plane.point (reduce q P) W) := by
  have hr' := transfer_root tr hr (by decide)
  obtain ⟨Z,hz,ez⟩ := spatial_chart hp hr
  obtain ⟨W,hw,_⟩ := spatial_chart hq hr'
  exact ⟨Z,W,model_flats hq hy hr',hx.enlarge hz,
    Carries.hollow (f:=Function.Embedding.refl _) hw hy,
    fun H _ f r hb he => hw.affine (tr H f r hb (ez.affine he))⟩

assert_kernel_only model_root
assert_kernel_only spatial_chart
assert_kernel_only model_flats
assert_kernel_only model_pop
assert_kernel_only joint_model
end Zakharov.Transport
