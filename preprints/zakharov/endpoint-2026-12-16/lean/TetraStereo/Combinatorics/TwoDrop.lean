import TetraStereo.Combinatorics.TwoDropSpan

/-! # A paired cubic evaluation separates a common vertex and excludes a midpoint

On a flat with equation f = 0, suppose multiplying the same coefficients by
either g or k represents the extra point through degree three. If these
representations agree, the preceding projection argument forces g − k to
be proportional to f. Three marker values rule this out. The difference
is then a nonzero cubic relation, so the ratio theorem applies.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 5} {q r s : Space p 5}
  {f g k : Space p 5 → ZMod p} {c : ι → ZMod p}

theorem two_drop (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (af : ∃ a : ZMod p, ∃ u : Space p 5, ∀ x, f x = a + ∑ j, u j * x j)
    (ag : ∃ a : ZMod p, ∃ u : Space p 5, ∀ x, g x = a + ∑ j, u j * x j)
    (ak : ∃ a : ZMod p, ∃ u : Space p 5, ∀ x, k x = a + ∑ j, u j * x j)
    (fv : ∀ i, f (v i) = 0) (fq : f q = 0) (fr : f r ≠ 0)
    (gr : g r = 0) (ks : k s = 0) (gq : g q = 1) (kq : k q = 1)
    (det : f r * g s + f s * k r ≠ 0)
    (eg : ∀ L : List (Fin 5), L.length ≤ 3 → ∑ i, c i * g (v i) * mon L (v i) = mon L q)
    (ek : ∀ L : List (Fin 5), L.length ≤ 3 → ∑ i, c i * k (v i) * mon L (v i) = mon L q) :
    (∀ i j, g (v i) = 0 → g (v j) = 0 → i = j) ∧
    ((2 : ZMod p) ≠ 0 → ∀ i j, v i + v j ≠ q + q) := by
  obtain ⟨a,u,af⟩ := af
  obtain ⟨t,ht⟩ : ∃ t, u t ≠ 0 := by
    by_contra! hu
    apply fr
    rw [af] at fq ⊢
    simpa [hu] using fq
  obtain ⟨hp,hf⟩ := drop_flat hv fresh ht (fun i => (af (v i)).symm.trans (fv i))
    ((af q).symm.trans fq)
  let w (i) := c i * g (v i)
  let z (i) := c i * k (v i)
  have ew := drop_cubic (v:=v) (q:=q) (w:=w) t eg
  have ez := drop_cubic (v:=v) (q:=q) (w:=z) t ek
  have kill : Kills (fun i j => v i (t.succAbove j)) (w-z) 4 := by
    intro l hl
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,ew l (by omega),ez l (by omega),sub_self]
  have ne : w - z ≠ 0 := by
    intro he
    have eq := sub_eq_zero.mp he
    let d (x) := g x - k x
    have ad : ∃ b : ZMod p, ∃ y : Space p 5, ∀ x, d x = b + ∑ j, y j * x j := by
      obtain ⟨b,y,hy⟩ := ag
      obtain ⟨e,h,hh⟩ := ak
      refine ⟨b-e,y-h,fun x => ?_⟩
      simp only [d,hy,hh,Pi.sub_apply,sub_mul,sum_sub_distrib]
      ring
    have dv (i) (hi : w i ≠ 0) : d (v i) = 0 :=
      sub_eq_zero.mpr (mul_left_cancel₀ (left_ne_zero_of_mul hi) (congrFun eq i))
    obtain ⟨b,hb⟩ := drop_span hp hf ew af ad fv fq (by simp [d,gq,kq]) dv
    have hr := hb r
    have hs := hb s
    simp only [d,gr,ks] at hr hs
    apply det
    apply (mul_eq_zero.mp _).resolve_left ht
    linear_combination f r * hs - f s * hr
  constructor
  · intro i j hi hj
    apply ew.ratio_injective hp hf kill ne
    simp [w,hi,hj]
  · intro h2 i j e
    apply ew.no_midpoint hp hf kill ne i j (1/2)
    intro l
    have h : v i (t.succAbove l) + v j (t.succAbove l) = q (t.succAbove l) + q (t.succAbove l) :=
      congrFun e (t.succAbove l)
    field_simp
    linear_combination -h

assert_kernel_only two_drop
#print axioms Zakharov.Lattice.two_drop
end Zakharov.Lattice
