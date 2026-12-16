import TetraStereo.Combinatorics.ShortExactRule

/-!
# Excluding polygonal projections from a heavy facet

Refine the coarse side bounds by retaining the saturated triangle in
the hollow chart and applying the simultaneous midpoint congruences.
-/
namespace Zakharov.Transport.Four
open Last Finset Family Family.Plane
open scoped Classical
variable {n q : ℕ} [Fact q.Prime] {Y : Fin n → Fin 4 → ZMod q}
    {b : Fin 3 → Row (Fin n)} {z : Fin 2 → Row (Fin n)}
theorem no_projects (hq : 2^1048576 < q) (hy : EmptySimplexPacking.Hollow q Y)
    {A : Matrix (Fin (3+1)) (Fin n) ℤ} (hr : Root Y A)
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i)
    (big : 19 ≤ n) (hc : Projects b) : False := by
  have hd : 2 * L 3 < n := by rw [three_exact]; clear hq; omega
  have hg : Cuts b := cuts hq hy hr gen
  obtain ⟨z,hf,ho,e⟩ := hc
  have fiber := point_rows hg hf e
  have count : 4 < #(univ.image fun i l => z l i) := by
    have le := card_le_mul_card_image (f:=fun i l => z l i) univ 4 fun q _ =>
      fiber _ q fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    clear hq; omega
  obtain ⟨x,y,fr,tri,_⟩ := classify z ho count (wide_projection hg hf e hd)
  have pop_le (u v : ℤ) : pop x y u v ≤ 4 := by
    obtain ⟨a,c,r,hr⟩ := fr.xform
    obtain ⟨w,g,s,hs⟩ := fr.yform
    apply fiber _ ![a*u+c*v+r,w*u+g*v+s]
    intro i hi l
    obtain ⟨hx,hy⟩ := (mem_filter.mp hi).2
    fin_cases l
    · change z 0 i = a*u+c*v+r
      rw [hr,hx,hy]
    · change z 1 i = w*u+g*v+s
      rw [hs,hx,hy]
  have mem (j) : (fun i => (z j i : ℚ)) ∈ integralRows A := by
    have pull (k) : Generated (fun i l => b l i) (fun _ => True) (b k) :=
      ⟨1,0,one_ne_zero,fun l => if l = k then 1 else 0,fun i _ => by simp⟩
    rw [chart_span hr.1 gen pull]
    obtain ⟨c,u,h⟩ := e j
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨Fin.cons (c:ℚ) (fun l => (u l:ℚ)),?_⟩
    funext i
    simp [sum_apply,Fin.sum_univ_succ,Matrix.row,chartRows,h]

  have lim := small_cost_prime hq (show 3 ≤ 6 by decide)
  obtain ⟨Z,hz⟩ := sheet_hollow hq hy tri
    (saturated_affine_prime hr.1 lim hr.2.2 (chart_form_mem hr.1 (mem 0) (mem 1) fr.uform))
    (saturated_affine_prime hr.1 lim hr.2.2 (chart_form_mem hr.1 (mem 0) (mem 1) fr.vform))
  have le : n ≤ 18 := tri.total ▸ Counts.triangle (triangle_masses hq pop_le hz)
  clear hq
  omega

assert_kernel_only no_projects
end Zakharov.Transport.Four
