import TetraStereo.Combinatorics.LatticePeak

/-! # Two quartic comparisons give cubic readings with common coefficients

Multiplying a comparison by an affine form removes the second marker.
Where the two comparisons can disagree, one of the forms vanishes.
This gives one choice of coefficients for both readings on the first support.
-/
namespace Zakharov.Lattice
open Finset EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} [Fact p.Prime] {v : Fin n → Space p 5}
  {F G H : Finset (Fin n)} {q r s : Space p 5} {u w : Fin n → ZMod p}
  {a b : ZMod p} {g k : Space p 5 → ZMod p}

theorem cut_affine
    (hu : ∀ L : List (Fin 5), L.length ≤ 4 →
      ∑ i, u i * mon L (v i) = mon L q - a * mon L r)
    (ga : ∃ d : ZMod p, ∃ m : Space p 5, ∀ x, g x = d + ∑ j, m j * x j)
    (gr : g r = 0) (gq : g q = 1) (L : List (Fin 5)) (hl : L.length ≤ 3) :
    ∑ i, u i * g (v i) * mon L (v i) = mon L q := by
  obtain ⟨d,m,form⟩ := ga
  have expand (x : Space p 5) (t : ZMod p) :
      t * g x * mon L x =
        d * (t * mon L x) + ∑ j, m j * (t * mon (j :: L) x) := by
    rw [form,mul_add,add_mul,mul_sum,sum_mul]
    simp only [mon,List.map_cons,List.prod_cons]
    ring_nf
  simp only [expand,sum_add_distrib,←mul_sum,hu L (by omega)]
  rw [sum_comm]
  have test (j : Fin 5) := hu (j :: L) (by simp; omega)
  simp only [←mul_sum,test,mul_sub,sum_sub_distrib]
  have base (x : Space p 5) :
      d * mon L x + ∑ j, m j * mon (j :: L) x = g x * mon L x := by
    simpa only [one_mul] using (expand x 1).symm
  have term (j : Fin 5) : m j * (a * mon (j :: L) r) = a * (m j * mon (j :: L) r) :=
    mul_left_comm _ _ _
  simp only [term,←mul_sum]
  have e := base q
  have f := base r
  rw [gq,one_mul] at e
  rw [gr,zero_mul] at f
  linear_combination e - a * f

theorem cut_on_support
    (hu : ∀ L : List (Fin 5), L.length ≤ 4 →
      ∑ i, u i * mon L (v i) = mon L q - a * mon L r)
    (hu0 : ∀ i, i ∉ F ∪ G → u i = 0)
    (ga : ∃ d : ZMod p, ∃ m : Space p 5, ∀ x, g x = d + ∑ j, m j * x j)
    (gG : ∀ i ∈ G, g (v i) = 0) (gr : g r = 0) (gq : g q = 1)
    {c : ↥F → ZMod p} (hc : ∀ i : ↥F, i.val ∉ G → c i = u i.val)
    (L : List (Fin 5)) (hl : L.length ≤ 3) :
    ∑ i : ↥F, c i * g (v i.val) * mon L (v i.val) = mon L q := by
  let f (i) := u i * g (v i) * mon L (v i)
  have vanish (i) (hi : i ∉ F) : f i = 0 := by
    by_cases h : i ∈ G
    · simp [f,gG i h]
    · simp [f,hu0 i (by simp [hi,h])]
  refine Eq.trans ?_ ((on_support F f vanish).trans (cut_affine hu ga gr gq L hl))
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.val ∈ G
  · simp [f,gG i.val h]
  · rw [hc i h]

theorem two_cut
    (hu : ∀ L : List (Fin 5), L.length ≤ 4 →
      ∑ i, u i * mon L (v i) = mon L q - a * mon L r)
    (hw : ∀ L : List (Fin 5), L.length ≤ 4 →
      ∑ i, w i * mon L (v i) = mon L q - b * mon L s)
    (hu0 : ∀ i, i ∉ F ∪ G → u i = 0)
    (hw0 : ∀ i, i ∉ F ∪ H → w i = 0)
    (agree : ∀ i, i ∉ G ∪ H → u i = w i)
    (ga : ∃ d : ZMod p, ∃ m : Space p 5, ∀ x, g x = d + ∑ j, m j * x j)
    (ka : ∃ d : ZMod p, ∃ m : Space p 5, ∀ x, k x = d + ∑ j, m j * x j)
    (gG : ∀ i ∈ G, g (v i) = 0) (kH : ∀ i ∈ H, k (v i) = 0)
    (gr : g r = 0) (ks : k s = 0) (gq : g q = 1) (kq : k q = 1) :
    ∃ c : ↥F → ZMod p,
      (∀ L : List (Fin 5), L.length ≤ 3 →
        ∑ i : ↥F, c i * g (v i.val) * mon L (v i.val) = mon L q) ∧
      (∀ L : List (Fin 5), L.length ≤ 3 →
        ∑ i : ↥F, c i * k (v i.val) * mon L (v i.val) = mon L q) := by
  let c (i : ↥F) := if i.val ∈ G then w i.val else u i.val
  refine ⟨c,cut_on_support hu hu0 ga gG gr gq ?_,cut_on_support hw hw0 ka kH ks kq ?_⟩
  · intro i hi
    simp [c,hi]
  · intro i hi
    by_cases h : i.val ∈ G
    · simp [c,h]
    · simp [c,h,agree i.val (by simp [h,hi])]

assert_kernel_only cut_affine
assert_kernel_only two_cut
#print axioms Zakharov.Lattice.two_cut
end Zakharov.Lattice
