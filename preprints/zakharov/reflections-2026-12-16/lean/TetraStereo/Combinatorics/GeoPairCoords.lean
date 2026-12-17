import TetraStereo.Combinatorics.GeoReducedMask

/-! Any three of the four tetrahedral coordinates generate every original base row. -/

namespace Zakharov.Family.Tetra

variable {n : ℕ} {f : Family 5 n} {B : Base f 3}

theorem permuted (P : Tetra B) (hp : Cover.Pulls B P.coord) {a b c d : Face.I}
    (hd : Face.Distinct a b c d) :
    Cover.Pulls B (fun i => ![((P.c i a).val : ℤ),(P.c i b).val,(P.c i c).val]) := by
  intro l
  obtain ⟨u,r,hu,R,hR⟩ := P.all_coords hp l
  refine ⟨u,r+3*R d,hu,![R a-R d,R b-R d,R c-R d],fun i _ => ?_⟩
  have total : ∑ j, tetraCoord P.c i j = 3 := by
    unfold tetraCoord
    exact_mod_cast P.total i
  rw [Small.order_sum hd] at total
  have h : tetraCoord P.c i d =
      3 - tetraCoord P.c i a - tetraCoord P.c i b - tetraCoord P.c i c := by omega
  rw [hR i trivial, Small.order_sum hd, h]
  simp [tetraCoord, Fin.sum_univ_succ]
  ring

assert_kernel_only permuted

end Zakharov.Family.Tetra
