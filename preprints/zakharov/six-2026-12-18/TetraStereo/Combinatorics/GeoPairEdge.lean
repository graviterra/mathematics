import TetraStereo.Combinatorics.GeoPairAll
import TetraStereo.Combinatorics.GeoPairCoords
import TetraStereo.Combinatorics.GeoReducedGood

/-!
# Whenever two facets meet in an occupied edge, at least one has a good mask
-/
namespace Zakharov.Family.Tetra
open Finset Face Pair
variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {a b c d : I}

theorem good_edge (P : Tetra B) (hp : Cover.Pulls B P.coord) (hd : Distinct a b c d)
    (hn : L 5 < n) (three : L 3 ≤ 9) (occ : ∃ i, facet P.c d i ∧ facet P.c c i) :
    Good (P.faceMask a b c d) ∨ Good (P.faceMask a b d c) := by
  have rev : Distinct a b d c := by unfold Distinct at *; tauto
  by_contra! bad
  obtain ⟨m,hm,hmi⟩ := bound_mask P hd bad.1
  obtain ⟨l,hl,hli⟩ := bound_mask P rev bad.2
  have sum (i) :
      (P.c i a).val+(P.c i b).val+(P.c i c).val+(P.c i d).val = 3 := by
    rw [← Chart.sum4 hd (fun j => (P.c i j).val)]
    exact P.total i
  have sub (i) : (P.c i a).val+(P.c i b).val+(P.c i c).val ≤ 3 ∧
      allowed m l (P.c i a) (P.c i b) (P.c i c) := by
    have et := sum i
    simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨by omega,or_iff_not_imp_left.mpr fun h => hmi i (Fin.ext (by omega)),
      or_iff_not_imp_left.mpr fun h => hli i (Fin.ext (by omega))⟩
  apply Pair.small (checked hm hl) _ three hn (fun i => P.c i a) (fun i => P.c i b)
    (fun i => P.c i c) (P.permuted hp hd) sub
  intro empty
  obtain ⟨i,hi,hj⟩ := occ
  change P.c i d = 0 at hi
  change P.c i c = 0 at hj
  have v := (sub i).2
  rw [hj,Fin.val_zero,empty] at v
  · contradiction
  · have e := sum i
    rw [hi,hj] at e
    simpa using e

theorem edges_of_size (P : Tetra B) (hp : Cover.Pulls B P.coord)
    (hn : L 5 < n) (three : L 3 ≤ 9) : P.Edges := by
  intro d c ne occ
  have choose : ∀ c d : I, d ≠ c → ∃ a b, Distinct a b c d := by decide +kernel
  obtain ⟨a,b,hd⟩ := choose c d ne
  have rev : Distinct a b d c := by unfold Distinct at *; tauto
  exact (P.good_edge hp hd hn three occ).imp (P.good_gain hp hd) (P.good_gain hp rev)

assert_kernel_only good_edge
assert_kernel_only edges_of_size
end Zakharov.Family.Tetra
