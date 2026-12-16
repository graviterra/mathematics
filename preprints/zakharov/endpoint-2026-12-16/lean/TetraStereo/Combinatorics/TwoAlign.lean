import TetraStereo.Combinatorics.TwoRelation
import TetraStereo.Combinatorics.TwoCut

/-! # The common cubic weights forced by 125 labels -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable [Fact p.Prime]

theorem two_collision (v : Option (Option (Fin n)) → Space p 5) (hn : 125 ≤ n) :
    ∃ w : Option (Option (Fin n)) → ZMod p, Kills v w 5 ∧ w ≠ 0 := by
  let F (w : Option (Option (Fin n)) → ZMod p) (l : Tests 5) := ∑ i, w i * evalTest l (v i)
  have hninj : ¬Function.Injective F := by
    intro inj
    have le := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_option,Fintype.card_fin] at le
    have l := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le
    have ct : Fintype.card (Tests 5) = 126 := by
      unfold Tests
      rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
      decide
    omega
  unfold Function.Injective at hninj
  push_neg at hninj
  obtain ⟨u,w,eq,ne⟩ := hninj
  refine ⟨u-w,?_,sub_ne_zero.mpr ne⟩
  intro l hl
  have he := congrFun eq (padded l (show l.length < 5 by omega))
  simp only [F,eval_padded] at he
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,he,sub_self]

variable [NeZero n]

theorem two_normalize (ho : HollowImage b) (hv : Hollow p (cloud p b))
    (hn : 125 ≤ n) (hr : Site b G r) (ne : ∀ i, cloud p b i ≠ point p r)
    (x : Space p 5) :
    ∃ u a, Rel (cloud p b) x (point p r) u 1 (-a) := by
  let V := pairCloud (cloud p b) x (point p r)
  obtain ⟨W,hw,nz⟩ := two_collision V hn
  let w (i) := W (some (some i))
  let d := W none
  let e := W (some none)
  have zero (l : List (Fin 5)) (hl : l.length ≤ 4) :
      d * mon l x + (e * mon l (point p r) + ∑ i, w i * mon l (cloud p b i)) = 0 := by
    have z := hw l (by omega)
    rw [Fintype.sum_option,Fintype.sum_option] at z
    exact z
  have non : d ≠ 0 := by
    intro h
    have one (l : List (Fin 5)) (hl : l.length ≤ 4) :
        ∑ i, w i * mon l (cloud p b i) = -e * mon l (point p r) := by
      rw [neg_mul]
      have he := zero l hl
      rw [h,zero_mul,zero_add] at he
      exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    obtain ⟨no,van⟩ := single_independent ho hv hn hr ne one
    apply nz
    funext i
    rcases i with _|(_|i)
    · exact h
    · exact neg_eq_zero.mp van
    · exact no i
  refine ⟨fun i => -(d⁻¹) * w i, -(d⁻¹ * e),?_⟩
  intro l hl
  simp only [mul_assoc,←mul_sum,neg_neg,one_mul]
  have z := zero l hl
  have he : ∑ i, w i * mon l (cloud p b i) = -(d * mon l x + e * mon l (point p r)) := by
    rw [←add_assoc, add_comm] at z
    exact eq_neg_of_add_eq_zero_left z
  rw [he,neg_mul_neg,mul_add,←mul_assoc,inv_mul_cancel₀ non,one_mul]

theorem two_weights (ho : HollowImage b) (hv : Hollow p (cloud p b))
    (hn : 125 ≤ n) (hq : Site b F q) (hr : Site b G r) (hs : Site b H s)
    (nr : ∀ i, cloud p b i ≠ point p r) (ns : ∀ i, cloud p b i ≠ point p s)
    {g k : Space p 5 → ZMod p}
    (ag : ∃ a : ZMod p, ∃ u : Space p 5, ∀ x, g x = a + ∑ j, u j * x j)
    (ak : ∃ a : ZMod p, ∃ u : Space p 5, ∀ x, k x = a + ∑ j, u j * x j)
    (gG : ∀ i ∈ G, g (cloud p b i) = 0) (kH : ∀ i ∈ H, k (cloud p b i) = 0)
    (gr : g (point p r) = 0) (ks : k (point p s) = 0)
    (gq : g (point p q) = 1) (kq : k (point p q) = 1) :
    ∃ c : ↥F → ZMod p, (∀ L : List (Fin 5), L.length ≤ 3 →
      ∑ i : ↥F, c i * g (cloud p b i.val) * mon L (cloud p b i.val) = mon L (point p q)) ∧
      (∀ L : List (Fin 5), L.length ≤ 3 →
      ∑ i : ↥F, c i * k (cloud p b i.val) * mon L (cloud p b i.val) = mon L (point p q)) := by
  obtain ⟨u,a,hu⟩ := two_normalize ho hv hn hr nr (point p q)
  obtain ⟨w,d,hw⟩ := two_normalize ho hv hn hs ns (point p q)
  have diff : Rel (cloud p b) (point p r) (point p s) (u - w) (-a) d := by
    intro l hl
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,hu l hl,hw l hl]
    ring
  have same (i) (hi : i ∉ G ∪ H) : u i = w i :=
    sub_eq_zero.mp (diff.outside ho hv hn hr hs i hi)
  refine two_cut (u:=u) (w:=w) (a:=a) (b:=d) ?_ ?_ (hu.outside ho hv hn hq hr)
    (hw.outside ho hv hn hq hs) same ag ak gG kH gr ks gq kq
  · intro l hl
    rw [hu l hl,one_mul,neg_mul,sub_eq_add_neg]
  · intro l hl
    rw [hw l hl,one_mul,neg_mul,sub_eq_add_neg]

assert_kernel_only two_weights
end Zakharov.Lattice
