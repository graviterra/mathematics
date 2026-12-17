import TetraStereo.Combinatorics.ThreeLayer
import TetraStereo.Combinatorics.RatioAction

/-! # A four-dimensional layer has at most 35 labels

If there is a cubic dependence, the two-slot identity recovers every
weight vector from 15 quadratic moments and five affine coefficients.
Otherwise the 35 cubic moments alone recover the weights.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] {v : ι → Space p 4}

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

theorem layer_cubic_small (hv : Hollow p v) {h : ι → ZMod p} (kill : Kills v h 4)
    (ne : h ≠ 0) : Fintype.card ι ≤ 20 := by
  have full (i) : h i ≠ 0 := fun eq => ne (funext (unique_zero hv kill eq))
  let pick (x : QuadLayer → ZMod p) :=
    if e : ∃ w, q_read v w = x then Classical.choose e else 0
  have same (w : ι → ZMod p) : q_read v w = q_read v (pick (q_read v w)) := by
    have ex : ∃ t, q_read v t = q_read v w := ⟨w,rfl⟩
    simp only [pick,dif_pos ex]
    exact (Classical.choose_spec ex).symm
  choose c a hc using fun w => Ratio.two_slot hv kill full (q_diff (same w))
  have inj : Function.Injective (fun w => (q_read v w,c w,a w)) := by
    intro w t e
    obtain ⟨m,r,b⟩ : q_read v w = q_read v t ∧ c w = c t ∧ a w = a t := by simpa using e
    funext i
    have eq := hc w i
    rw [r,b,hc t] at eq
    simp only [Pi.sub_apply,m] at eq
    exact sub_left_inj.mp eq.symm
  have le := Fintype.card_le_of_injective _ inj
  have num : Fintype.card QuadLayer = 15 := by
    unfold QuadLayer
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,num,ZMod.card,
    ←pow_succ',←pow_add] at le
  have lt := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le
  omega

theorem layer_cap_35 (hv : Hollow p v) : Fintype.card ι ≤ 35 := by
  by_contra! big
  let F (w : ι → ZMod p) (l : Tests 4) := ∑ i, w i * evalTest l (v i)
  have ct : Fintype.card (Tests 4) = 35 := by
    unfold Tests
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  obtain ⟨u,t,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,ZMod.card,ct]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt big)
  have kill : Kills v (u-t) 4 := by
    intro l hl
    have eq := congrFun he (padded l (show l.length < 4 by omega))
    simp only [F,eval_padded] at eq
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,eq,sub_self]
  have := layer_cubic_small hv kill (sub_ne_zero.mpr ne)
  omega

assert_kernel_only layer_cubic_small
assert_kernel_only layer_cap_35

theorem three_affine_cap (hv : Hollow p v) :
    ∃ E : Finset ι, E.card ≤ 30 ∧
      ∀ w : ι → ZMod p, Kills v w 2 → (∀ i ∈ E, w i = 0) → ∀ i, w i = 0 := by
  by_cases h : Fintype.card ι ≤ 30
  · exact ⟨univ,by simpa,fun _ _ z i => z i (mem_univ i)⟩
  have h35 := layer_cap_35 hv
  obtain ⟨A,_,size,ind⟩ := layer_frame hv univ (by rw [card_univ]; omega)
  refine ⟨Aᶜ,by rw [card_compl]; omega,?_⟩
  exact fun w kill z => ind w kill (fun i hi => z i (mem_compl.mpr hi))

theorem three_quadratic_cap (hv : Hollow p v) :
    ∃ E : Finset ι, E.card ≤ 26 ∧
      ∀ w : ι → ZMod p, Kills v w 3 → (∀ i ∈ E, w i = 0) → ∀ i, w i = 0 :=
  three_quadratic_fit hv (layer_cap_35 hv) (by decide)

assert_kernel_only three_affine_cap
assert_kernel_only three_quadratic_cap
#print axioms Zakharov.Lattice.layer_cap_35
#print axioms Zakharov.Lattice.three_affine_cap
#print axioms Zakharov.Lattice.three_quadratic_cap
end Zakharov.Lattice
