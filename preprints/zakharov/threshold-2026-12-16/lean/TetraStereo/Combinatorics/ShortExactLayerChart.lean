import TetraStereo.Combinatorics.ShortExactLayerRank
import TetraStereo.Combinatorics.ShortExactSideCap

/-!
# Nine labels in a level of a four-dimensional chart

The binary reading is a coordinate of the chart after a common
change of basis. Delete it on each layer, retaining all restricted
readings. A terminal test of rank at most one would then cover the
nine labels by two planes, each having at most four labels.
-/
namespace Zakharov.Transport.Trio
open Finset Last ShortDimension EmptySimplexPacking
variable {n l t q : ℕ} [Fact q.Prime] {Z : Fin n → Fin 4 → ZMod q}

theorem layer_chart (hz : Hollow q Z) {R : Row (Fin n)} (hr : Short.affine Z R)
    {i j : Fin n} (hi : R i = 0) (hj : R j = 1)
    (f : Fin l ↪ Fin n) {a : ℤ} (hf : ∀ u, R (f u) = a) :
    ∃ W : Fin l → Fin 3 → ZMod q, Hollow q W ∧ Carries (Z ∘ f) W := by
  letI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨Y,hy⟩ := Family.many_fields (d:=1) (e:=3) Z (fun _ i => (R i : ZMod q))
    (fun _ => hr) (fun c v e => by
      have hc : c = 0 := by simpa [Fin.sum_univ_one,hi] using e i
      exact ⟨hc,fun k => by fin_cases k; simpa [Fin.sum_univ_one,hj,hc] using e j⟩)
  let W (u : Fin l) (k : Fin 3) := Y k (f u)
  have incl : Carries (Z ∘ f) W := by
    rintro _ ⟨⟨c,v⟩,rfl⟩
    obtain ⟨s,b,w,e⟩ := hy (ev Z (c,v)) ⟨c,v,fun _ => rfl⟩
    refine ⟨(b+w 0*(a : ZMod q),s),?_⟩
    funext u
    change b + w 0 * (a : ZMod q) + ∑ k, s k * Y k (f u) = ev Z (c,v) (f u)
    rw [e,Fin.sum_univ_one,hf,add_comm]
  exact ⟨W,incl.hollow hz,incl⟩

theorem layer_high (hq : 2^1048576 < q) (big : 9 ≤ l) (hz : Hollow q Z)
    {R : Row (Fin n)} (hr : Short.affine Z R) {i j : Fin n} (hi : R i = 0) (hj : R j = 1)
    (f : Fin l ↪ Fin n) {a : ℤ} (hf : ∀ u, R (f u) = a)
    {A : Matrix (Fin (t+1)) (Fin l) ℤ} (root : Root (Z ∘ f) A) : 2 ≤ t := by
  by_contra! low
  obtain ⟨W,hw,incl⟩ := layer_chart hz hr hi hj f hf
  have aff (k) : Short.affine W (A.row k) := incl.affine (f:=id) (root.2.2 k)
  obtain ⟨d,hd,b,_,ho,hm,_⟩ := saturated_projection ⟨0,by clear hq; omega⟩ root.1 root.2.1
  obtain ⟨r,u,v,ne,vals⟩ := hollow_line ⟨0,by clear hq; omega⟩ (by clear hq; omega) ho
  have small := two_levels_prime (d:=2) hw root.1 (small_cost_prime hq (by clear hq; omega))
    aff (hm r) ne vals
  rw [Last.two] at small
  clear hq
  omega

assert_kernel_only layer_chart
assert_kernel_only layer_high
end Zakharov.Transport.Trio
