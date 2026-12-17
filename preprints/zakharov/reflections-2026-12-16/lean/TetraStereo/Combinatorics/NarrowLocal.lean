import TetraStereo.Combinatorics.SlotCapLocal

/-! # Protected rows with a spanning complement

The two-slot matrix is diagonal on the protected labels and zero between
them and their complement. Testing a quadratic relation supported on the
protected labels gives an affine function which vanishes on the complement.
When that complement spans, the affine function must vanish everywhere.
Fifteen quadratic moments then suffice to recover all protected weights.
-/
namespace Zakharov.Lattice

open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4}

namespace Narrow
private abbrev QuadLayer := Sym (Option (Fin 4)) 2

private def q_read (v : ι → Space p 4) (w : ι → ZMod p) (q : QuadLayer) :=
  ∑ i, w i * (q.val.map (fun j => Option.elim j 1 (v i))).prod

private theorem q_diff {w t : ι → ZMod p} (he : q_read v w = q_read v t) :
    Kills v (w - t) 3 := by
  intro l hl
  let q : QuadLayer := ⟨(↑(l.map some) : Multiset (Option (Fin 4))) +
    Multiset.replicate (2-l.length) none, by simp; omega⟩
  have eq : ∑ i, w i * mon l (v i) = ∑ i, t i * mon l (v i) := by
    simpa [q,q_read,mon,List.map_map,Function.comp_def] using congrFun he q
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,eq,sub_self]

theorem localize15 {w : ι → ZMod p} (kill : Kills v w 4)
    (a : κ ↪ ι) (safe : ∀ i, Safe4 v (a i)) (many : 15 < Fintype.card κ)
    (spans : ∀ u : Option (Fin 4) → ZMod p,
      (∀ i, (∀ j, i ≠ a j) → layer_read u (v i) = 0) → u = 0)
    {i : ι} (hi : Safe4 v i) : w i = 0 := by
  by_contra nz
  have hp := (Fact.out : p.Prime).two_le
  let B := (shift v w)^[p-2] spike
  let V := v ∘ a
  have non (j : κ) : B (V j + V j) ≠ 0 := by
    have eq := (low_const (low_iterate kill (p-1)) (by ring_nf; omega) (v (a j)) (v i)).1
    rw [hi.diagonal,show p-1=p-2+1 by omega,Function.iterate_succ_apply',shift] at eq
    rw [sum_eq_single_of_mem (a j) (mem_univ _) (fun k _ hk => by
      rw [(safe j).off hk.symm,mul_zero])] at eq
    intro e
    exact (pow_ne_zero _ nz) (eq.symm.trans (mul_eq_zero_of_right _ e))
  have diag (j : κ) (u : κ → ZMod p) :
      shift V u B (V j) = u j * B (V j + V j) := by
    unfold shift
    apply sum_eq_single_of_mem j (mem_univ _)
    intro k _ ne
    exact mul_eq_zero_of_right _ ((safe j).off (a.injective.ne ne.symm) w)
  have num : Fintype.card QuadLayer = 15 := by
    unfold QuadLayer
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  obtain ⟨u,t,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (q_read V) (by
    simp only [Fintype.card_fun,num,ZMod.card]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt many)
  obtain ⟨c,b,hb⟩ := Ratio.affine_of_low
    (degree_drop (low_iterate kill (p-2)) (q_diff eq)) (by ring_nf; omega)
  let f (j : Option (Fin 4)) := j.elim c b
  have atPoint (x) : shift V (u-t) B x = layer_read f x := hb x
  have zero : f = 0 := by
    refine spans f fun j hj => ?_
    rw [← atPoint,shift]
    refine sum_eq_zero fun k _ => ?_
    rw [add_comm]
    exact mul_eq_zero_of_right _ ((safe k).off (hj k).symm w)
  apply ne
  funext j
  have h := atPoint (V j)
  rw [diag,zero] at h
  have hz : (u-t) j * B (V j + V j) = 0 := by simpa [layer_read] using h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (non j))

theorem marked_local {n : ℕ} (x : Fin n → Space p 4)
    (hv : Hollow p x) (hn : 34 ≤ n) (b : Fin n ↪ ι)
    (matchV : ∀ i, x i = v (b i)) (S : Finset (Fin n)) (small : S.card ≤ 18)
    (safe : ∀ i, i ∉ S → Safe4 v (b i)) {w : ι → ZMod p} (kill : Kills v w 4)
    (i : Fin n) (hi : i ∉ S) : w (b i) = 0 := by
  let a : ↥(Sᶜ) ↪ ι := (Function.Embedding.subtype (· ∈ Sᶜ)).trans b
  have protect (j) : Safe4 v (a j) := safe j.val (mem_compl.mp j.property)
  by_cases big : 11 < S.card
  · refine localize15 kill a protect (by rw [Fintype.card_coe,card_compl,Fintype.card_fin]; omega)
      (fun u hz => ?_) (safe _ hi)
    by_contra ne
    refine big.not_ge (layer_cap hv S ne fun j hj => ?_)
    rw [matchV]
    apply hz
    intro k eq
    have e : j = k.val := b.injective eq
    exact mem_compl.mp k.property (e ▸ hj)
  exact localize4 kill a protect (by rw [Fintype.card_coe,card_compl,Fintype.card_fin]; omega)
    (safe _ hi)

assert_kernel_only localize15
assert_kernel_only marked_local
#print axioms Zakharov.Lattice.Narrow.marked_local
end Narrow
end Zakharov.Lattice
