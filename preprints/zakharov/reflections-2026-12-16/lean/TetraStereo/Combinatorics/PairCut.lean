import TetraStereo.Combinatorics.PairSites

/-! # Eliminating a second carrier

If all marked points lie in the first flat and the two carriers meet at
one label, a localized quartic relation is supported on the first carrier.
There is no restriction here on the number of marked points.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

variable {κ : Type} [Fintype κ] {z : κ → Fin 5 → ℤ}
  {v : Fin n → Space p 5} {w : Fin n ⊕ κ → ZMod p} [Fact p.Prime]

omit [Fact p.Prime] in
theorem marked_product (hw : Kills (marked v z) w 5)
    {a : ZMod p} {u : Space p 5}
    (zero : ∀ i, a + ∑ j, u j * point p (z i) j = 0) :
    Kills v (fun i => w (.inl i) * (a + ∑ j, u j * v i j)) 4 := by
  let V := marked v z
  have expand (l : List (Fin 5)) (i : Fin n ⊕ κ) :
      w i * (a + ∑ j, u j * V i j) * mon l (V i) =
      a * (w i * mon l (V i)) + ∑ j, u j * (w i * mon (j :: l) (V i)) := by
    rw [mul_add,add_mul,mul_sum,sum_mul]
    simp only [mon,List.map_cons,List.prod_cons]
    ring_nf
  intro l hl
  have h : ∑ i, w i * (a + ∑ j, u j * V i j) * mon l (V i) = 0 := by
    simp only [expand,sum_add_distrib,←mul_sum,V,hw l (by omega),mul_zero,zero_add]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => by rw [←mul_sum,hw (j :: l) (by simp; omega),mul_zero]
  simpa [V,marked,Fintype.sum_sum_type,zero] using h

theorem eliminate_across (hv : Hollow p v)
    (fg : ∃ i, i ∈ F ∧ i ∈ G)
    {g : Fin n → ZMod p} (hg : Section v g) (van : ∀ i ∈ G, g i = 0)
    {a : ZMod p} {u : Space p 5}
    (cut : ∀ i, a + ∑ j, u j * v i j = 0 ↔ i ∈ F)
    (zero : ∀ i, a + ∑ j, u j * point p (z i) j = 0)
    (hw : Kills (marked v z) w 5)
    (out : ∀ i, i ∉ F ∪ G → w (.inl i) = 0) (i) (hi : i ∉ F) :
    w (.inl i) = 0 := by
  by_cases gi : i ∈ G
  · obtain ⟨x,xf,xg⟩ := fg
    obtain ⟨r,hr⟩ := hg.project hv van
    have kill := marked_product hw zero
    let c (l) := w (.inl l) * (a + ∑ j, u j * v l j)
    have off (l) (hl : l ∉ G) : c l = 0 := by
      by_cases lf : l ∈ F
      · exact mul_eq_zero_of_right _ ((cut l).mpr lf)
      exact mul_eq_zero_of_left (out l (by simp [hl,lf])) _
    have vanish : c i = 0 := unique_zero hr (kill_project kill off r)
      (a:=⟨x,xg⟩) (mul_eq_zero_of_right _ ((cut x).mpr xf)) ⟨i,gi⟩
    exact (mul_eq_zero.mp vanish).resolve_right (mt (cut i).mp hi)
  exact out i (by simp [gi,hi])

theorem pair_cut [NeZero n] (hp : 3 < p) (hn : 113 ≤ n) (ho : HollowImage b)
    (hv : Hollow p (cloud p b)) (hf : Peak b F) (hg : Peak b G)
    (fg : ∃ i, i ∈ F ∧ i ∈ G)
    {a : ZMod p} {u : Space p 5}
    (cut : ∀ i, a + ∑ j, u j * cloud p b i j = 0 ↔ i ∈ F)
    (zero : ∀ i, a + ∑ j, u j * point p (z i) j = 0)
    (keep : ∀ i, Carried b (F ∪ G) (z i))
    (hw : Kills (marked (cloud p b) z) w 5)
    (i) (hi : i ∉ F) : w (.inl i) = 0 := by
  obtain ⟨g,gg,van⟩ := section_of_peak (p:=p) ho hg
  apply eliminate_across hv fg gg van cut zero hw _ i hi
  exact fun l hl => three_113 hp ho hv hn hf hf hg
    (fun t => by simpa using keep t) hw l (by simpa using hl)

assert_kernel_only marked_product
assert_kernel_only eliminate_across
assert_kernel_only pair_cut
#print axioms Zakharov.Lattice.pair_cut
end Zakharov.Lattice
