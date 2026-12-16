import TetraStereo.Combinatorics.NarrowCover
import TetraStereo.Combinatorics.NarrowDrop

/-! # Two marked cubic comparisons at 34 vertices

A single marker is independent of the old cubic columns. With two
markers the count forces a relation, confined to their two carriers.
Normalizing two such relations at a common marker makes them agree
away from the two other carriers, as their difference is confined too.
-/
namespace Zakharov.Lattice.Narrow
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 4 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 4 → ℤ}

variable [NeZero n] [Fact p.Prime]

def Rel (v : Fin n → Space p 4) (x y : Space p 4) (w : Fin n → ZMod p)
    (a d : ZMod p) : Prop :=
  ∀ l : List (Fin 4), l.length ≤ 3 →
    ∑ i, w i * mon l (v i) = a * mon l x + d * mon l y

omit [NeZero n] in
theorem Rel.outside (ho : HollowImage b) (huv : UnitConfig (fun i j => b j i))
    (hv : Hollow p (cloud p b)) (hn : 34 ≤ n) (hq : Site b F q) (hr : Site b G r)
    {w : Fin n → ZMod p} {a d : ZMod p}
    (rel : Rel (cloud p b) (point p q) (point p r) w a d)
    (i : Fin n) (hi : i ∉ F ∪ G) : w i = 0 := by
  let V := pairCloud (cloud p b) (point p q) (point p r)
  let W (x : Option (Option (Fin n))) := x.elim (-a) (fun z => z.elim (-d) w)
  have kill : Kills V W 4 := by
    intro l hl
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [W,V,pairCloud,SlotCap.extend,Option.elim]
    rw [rel l (by omega)]
    ring
  have small : (F ∪ G).card ≤ 18 :=
    (card_union_le F G).trans (Nat.add_le_add (nine ho huv hq.peak) (nine ho huv hr.peak))
  let a' : Fin n ↪ Option (Option (Fin n)) :=
    ⟨fun j => some (some j),fun _ _ e => Option.some.inj (Option.some.inj e)⟩
  exact marked_local _ hv hn a' (v:=V) (fun _ => rfl) _ small
    (fun _ h => pair_safe hq hr hv h) kill i hi

theorem single_independent (ho : HollowImage b) (huv : UnitConfig (fun i j => b j i))
    (hv : Hollow p (cloud p b)) (hn : 34 ≤ n) (hq : Site b F q)
    (ne : ∀ i, cloud p b i ≠ point p q)
    {w : Fin n → ZMod p} {a : ZMod p}
    (rel : ∀ l : List (Fin 4), l.length ≤ 3 →
      ∑ i, w i * mon l (cloud p b i) = a * mon l (point p q)) :
    (∀ i, w i = 0) ∧ a = 0 := by
  have both : Rel (cloud p b) (point p q) (point p q) w a 0 := by
    intro l hl
    simp [rel l hl]
  have hz (i) (hi : i ∉ F) : w i = 0 := both.outside ho huv hv hn hq hq i (by simpa)
  let W (x : Option (Fin n)) := x.elim (-a) w
  have kill : Kills (SlotCap.extend (cloud p b) (point p q)) W 4 := by
    intro l hl
    rw [Fintype.sum_option]
    simp only [W,SlotCap.extend,Option.elim,rel l (by omega),neg_mul,neg_add_cancel]
  obtain ⟨z,rep⟩ := hq.peak.1
  obtain ⟨u,⟨k,nz⟩,zero⟩ := SlotCap.normal (p:=p) ho rep
  let f (l : Option (Fin 4)) := l.elim (-(∑ j, u j * (z j : ZMod p))) u
  have vanish (j) (hj : W (some j) ≠ 0) : layer_read f (cloud p b j) = 0 := by
    have mem : j ∈ F := by_contra fun no => hj (hz j no)
    simp [layer_read,f,cloud,reduce,zero j mem]
  have all : W = 0 := by
    by_contra bad
    have hf := cubic_marked_span kill hv ne bad f vanish
    exact nz (congrFun hf (some k))
  exact ⟨fun j => congrFun all (some j),neg_eq_zero.mp (congrFun all none)⟩

assert_kernel_only Rel.outside
assert_kernel_only single_independent
end Zakharov.Lattice.Narrow

namespace Zakharov.Lattice.Narrow
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 4 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 4 → ℤ}
variable [Fact p.Prime]

theorem two_collision (v : Option (Option (Fin n)) → Space p 4) (hn : 34 ≤ n) :
    ∃ w : Option (Option (Fin n)) → ZMod p, Kills v w 4 ∧ w ≠ 0 := by
  let F (w : Option (Option (Fin n)) → ZMod p) (l : Tests 4) := ∑ i, w i * evalTest l (v i)
  have hninj : ¬Function.Injective F := by
    intro inj
    have le := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_option,Fintype.card_fin] at le
    have l := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le
    have ct : Fintype.card (Tests 4) = 35 := by
      unfold Tests
      rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
      decide
    omega
  unfold Function.Injective at hninj
  push_neg at hninj
  obtain ⟨u,w,eq,ne⟩ := hninj
  refine ⟨u-w,?_,sub_ne_zero.mpr ne⟩
  intro l hl
  have he := congrFun eq (padded l (show l.length < 4 by omega))
  simp only [F,eval_padded] at he
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,he,sub_self]

variable [NeZero n]

theorem two_normalize (ho : HollowImage b) (huv : UnitConfig (fun i j => b j i)) (hv : Hollow p (cloud p b))
    (hn : 34 ≤ n) (hr : Site b G r) (ne : ∀ i, cloud p b i ≠ point p r)
    (x : Space p 4) :
    ∃ u a, Rel (cloud p b) x (point p r) u 1 (-a) := by
  let V := pairCloud (cloud p b) x (point p r)
  obtain ⟨W,hw,nz⟩ := two_collision V hn
  let w (i) := W (some (some i))
  let d := W none
  let e := W (some none)
  have zero (l : List (Fin 4)) (hl : l.length ≤ 3) :
      d * mon l x + (e * mon l (point p r) + ∑ i, w i * mon l (cloud p b i)) = 0 := by
    have z := hw l (by omega)
    rw [Fintype.sum_option,Fintype.sum_option] at z
    exact z
  have non : d ≠ 0 := by
    intro h
    have one (l : List (Fin 4)) (hl : l.length ≤ 3) :
        ∑ i, w i * mon l (cloud p b i) = -e * mon l (point p r) := by
      rw [neg_mul]
      have he := zero l hl
      rw [h,zero_mul,zero_add] at he
      exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    obtain ⟨no,van⟩ := single_independent ho huv hv hn hr ne one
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

theorem two_weights (ho : HollowImage b) (huv : UnitConfig (fun i j => b j i)) (hv : Hollow p (cloud p b))
    (hn : 34 ≤ n) (hq : Site b F q) (hr : Site b G r) (hs : Site b H s)
    (nr : ∀ i, cloud p b i ≠ point p r) (ns : ∀ i, cloud p b i ≠ point p s)
    {g k : Space p 4 → ZMod p}
    (ag : ∃ a : ZMod p, ∃ u : Space p 4, ∀ x, g x = a + ∑ j, u j * x j)
    (ak : ∃ a : ZMod p, ∃ u : Space p 4, ∀ x, k x = a + ∑ j, u j * x j)
    (gG : ∀ i ∈ G, g (cloud p b i) = 0) (kH : ∀ i ∈ H, k (cloud p b i) = 0)
    (gr : g (point p r) = 0) (ks : k (point p s) = 0)
    (gq : g (point p q) = 1) (kq : k (point p q) = 1) :
    ∃ c : ↥F → ZMod p, (∀ L : List (Fin 4), L.length ≤ 2 →
      ∑ i : ↥F, c i * g (cloud p b i.val) * mon L (cloud p b i.val) = mon L (point p q)) ∧
      (∀ L : List (Fin 4), L.length ≤ 2 →
      ∑ i : ↥F, c i * k (cloud p b i.val) * mon L (cloud p b i.val) = mon L (point p q)) := by
  obtain ⟨u,a,hu⟩ := two_normalize ho huv hv hn hr nr (point p q)
  obtain ⟨w,d,hw⟩ := two_normalize ho huv hv hn hs ns (point p q)
  have diff : Rel (cloud p b) (point p r) (point p s) (u - w) (-a) d := by
    intro l hl
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,hu l hl,hw l hl]
    ring
  have same (i) (hi : i ∉ G ∪ H) : u i = w i :=
    sub_eq_zero.mp (diff.outside ho huv hv hn hr hs i hi)
  refine two_cut (u:=u) (w:=w) (a:=a) (b:=d) ?_ ?_ (hu.outside ho huv hv hn hq hr)
    (hw.outside ho huv hv hn hq hs) same ag ak gG kH gr ks gq kq
  · intro l hl
    rw [hu l hl,one_mul,neg_mul,sub_eq_add_neg]
  · intro l hl
    rw [hw l hl,one_mul,neg_mul,sub_eq_add_neg]

assert_kernel_only two_weights
end Zakharov.Lattice.Narrow
