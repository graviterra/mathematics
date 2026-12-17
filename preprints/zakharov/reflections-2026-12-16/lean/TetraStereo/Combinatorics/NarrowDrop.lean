import TetraStereo.Combinatorics.NarrowRatio
import TetraStereo.Combinatorics.LatticePeak

/-! # Projecting two cubic comparisons onto a common three-flat

The affine factors that remove the second markers reduce the degree
by one. The quadratic readings on the first carrier use compatible
weights. Independent separating forms force the readings to differ, so
their difference supplies a nonzero relation for the ratio test.
-/
namespace Zakharov.Lattice.Narrow
open Finset EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} [Fact p.Prime] {v : Fin n → Space p 4}
  {F G H : Finset (Fin n)} {q r s : Space p 4} {u w : Fin n → ZMod p}
  {a b : ZMod p} {g k : Space p 4 → ZMod p}

theorem cut_affine
    (hu : ∀ L : List (Fin 4), L.length ≤ 3 →
      ∑ i, u i * mon L (v i) = mon L q - a * mon L r)
    (ga : ∃ d : ZMod p, ∃ m : Space p 4, ∀ x, g x = d + ∑ j, m j * x j)
    (gr : g r = 0) (gq : g q = 1) (L : List (Fin 4)) (hl : L.length ≤ 2) :
    ∑ i, u i * g (v i) * mon L (v i) = mon L q := by
  obtain ⟨d,m,form⟩ := ga
  have expand (x : Space p 4) (t : ZMod p) :
      t * g x * mon L x =
        d * (t * mon L x) + ∑ j, m j * (t * mon (j :: L) x) := by
    rw [form,mul_add,add_mul,mul_sum,sum_mul]
    simp only [mon,List.map_cons,List.prod_cons]
    ring_nf
  simp only [expand,sum_add_distrib,←mul_sum,hu L (by omega)]
  rw [sum_comm]
  have test (j : Fin 4) := hu (j :: L) (by simp; omega)
  simp only [←mul_sum,test,mul_sub,sum_sub_distrib]
  have base (x : Space p 4) :
      d * mon L x + ∑ j, m j * mon (j :: L) x = g x * mon L x := by
    simpa only [one_mul] using (expand x 1).symm
  have term (j : Fin 4) : m j * (a * mon (j :: L) r) = a * (m j * mon (j :: L) r) :=
    mul_left_comm _ _ _
  simp only [term,←mul_sum]
  have e := base q
  have f := base r
  rw [gq,one_mul] at e
  rw [gr,zero_mul] at f
  linear_combination e - a * f

theorem cut_on_support
    (hu : ∀ L : List (Fin 4), L.length ≤ 3 →
      ∑ i, u i * mon L (v i) = mon L q - a * mon L r)
    (hu0 : ∀ i, i ∉ F ∪ G → u i = 0)
    (ga : ∃ d : ZMod p, ∃ m : Space p 4, ∀ x, g x = d + ∑ j, m j * x j)
    (gG : ∀ i ∈ G, g (v i) = 0) (gr : g r = 0) (gq : g q = 1)
    {c : ↥F → ZMod p} (hc : ∀ i : ↥F, i.val ∉ G → c i = u i.val)
    (L : List (Fin 4)) (hl : L.length ≤ 2) :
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
    (hu : ∀ L : List (Fin 4), L.length ≤ 3 →
      ∑ i, u i * mon L (v i) = mon L q - a * mon L r)
    (hw : ∀ L : List (Fin 4), L.length ≤ 3 →
      ∑ i, w i * mon L (v i) = mon L q - b * mon L s)
    (hu0 : ∀ i, i ∉ F ∪ G → u i = 0)
    (hw0 : ∀ i, i ∉ F ∪ H → w i = 0)
    (agree : ∀ i, i ∉ G ∪ H → u i = w i)
    (ga : ∃ d : ZMod p, ∃ m : Space p 4, ∀ x, g x = d + ∑ j, m j * x j)
    (ka : ∃ d : ZMod p, ∃ m : Space p 4, ∀ x, k x = d + ∑ j, m j * x j)
    (gG : ∀ i ∈ G, g (v i) = 0) (kH : ∀ i ∈ H, k (v i) = 0)
    (gr : g r = 0) (ks : k s = 0) (gq : g q = 1) (kq : k q = 1) :
    ∃ c : ↥F → ZMod p,
      (∀ L : List (Fin 4), L.length ≤ 2 →
        ∑ i : ↥F, c i * g (v i.val) * mon L (v i.val) = mon L q) ∧
      (∀ L : List (Fin 4), L.length ≤ 2 →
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
#print axioms Zakharov.Lattice.Narrow.two_cut
end Zakharov.Lattice.Narrow

namespace Zakharov.Lattice.Narrow
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {q : Space p 4} {u : Space p 4} {a : ZMod p}
  {w : ι → ZMod p} {t : Fin 4}

omit [Fact p.Prime] in
/-- Drop a coordinate to restrict the quadratic evaluation to a three-flat. -/
theorem drop_quad (t : Fin 4)
    (he : ∀ L : List (Fin 4), L.length ≤ 2 → ∑ i, w i * mon L (v i) = mon L q) :
    Ratio.Eval (fun i j => v i (t.succAbove j)) (fun j => q (t.succAbove j)) w := by
  intro L hl
  simpa only [mon,List.map_map,Function.comp_def]
    using he (L.map t.succAbove) (by simpa)

omit [Fintype ι] in
theorem drop_flat (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (ht : u t ≠ 0) (fv : ∀ i, a + ∑ j, u j * v i j = 0)
    (fq : a + ∑ j, u j * q j = 0) :
    Hollow p (fun i j => v i (t.succAbove j)) ∧
    ∀ i, (fun j => v i (t.succAbove j)) ≠ (fun j => q (t.succAbove j)) := by
  constructor
  · intro b hb
    apply hv b
    have hs (l : Fin 3) : ∑ i, v (b i) (t.succAbove l) = 0 := by
      simpa only [sum_apply,Pi.zero_apply] using congrFun hb l
    have h0 (i) : ∑ l, u l * v (b i) l = -a := eq_neg_of_add_eq_zero_right (fv (b i))
    have hz : ∑ l, u l * (∑ i, v (b i) l) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      simp [h0,nsmul_eq_mul]
    rw [Fin.sum_univ_succAbove _ t] at hz
    simp only [hs,mul_zero,sum_const_zero,add_zero] at hz
    funext l
    simp only [sum_apply,Pi.zero_apply]
    by_cases e : l = t
    · subst l
      exact (mul_eq_zero.mp hz).resolve_left ht
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    exact hs j
  · intro i he
    have hs (l : Fin 3) : v i (t.succAbove l) = q (t.succAbove l) := congrFun he l
    apply fresh i
    funext l
    by_cases e : l = t
    · subst l
      have h := add_left_cancel ((fv i).trans fq.symm)
      rw [Fin.sum_univ_succAbove _ t,Fin.sum_univ_succAbove (fun j => u j * q j) t] at h
      simp only [hs] at h
      exact mul_left_cancel₀ ht (add_right_cancel h)
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    exact hs j

theorem drop_span {f d : Space p 4 → ZMod p}
    (hv : Hollow p (fun i j => v i (t.succAbove j)))
    (fresh : ∀ i, (fun j => v i (t.succAbove j)) ≠ (fun j => q (t.succAbove j)))
    (hw : Ratio.Eval (fun i j => v i (t.succAbove j)) (fun j => q (t.succAbove j)) w)
    (af : ∀ x, f x = a + ∑ j, u j * x j)
    (ad : ∃ b : ZMod p, ∃ y : Space p 4, ∀ x, d x = b + ∑ j, y j * x j)
    (fv : ∀ i, f (v i) = 0) (fq : f q = 0) (dq : d q = 0)
    (dv : ∀ i, w i ≠ 0 → d (v i) = 0) :
    ∃ z : ZMod p, ∀ x, u t * d x = z * f x := by
  obtain ⟨b,y,ad⟩ := ad
  let C := u t * b - y t * a
  let B (l : Fin 3) := u t * y (t.succAbove l) - y t * u (t.succAbove l)
  have e (x) : u t * d x - y t * f x =
      C + Ratio.read B (fun j => x (t.succAbove j)) := by
    rw [ad,af,Fin.sum_univ_succAbove (fun j => y j * x j) t,
      Fin.sum_univ_succAbove (fun j => u j * x j) t]
    simp only [C,Ratio.read,B,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
    ring
  have z : B = 0 := by
    apply hw.span hv fresh (c := -C)
    intro i hi
    apply eq_neg_of_add_eq_zero_right
    rw [←e, fv, dv i hi, mul_zero,mul_zero,sub_zero]
  have same (x) : u t * d x - y t * f x = C := by
    rw [e,z]
    simp [Ratio.read]
  have cz : C = 0 := by simpa [fq,dq] using (same q).symm
  exact ⟨y t, fun x => sub_eq_zero.mp ((same x).trans cz)⟩

assert_kernel_only drop_flat
assert_kernel_only drop_quad
assert_kernel_only drop_span
end Zakharov.Lattice.Narrow

namespace Zakharov.Lattice.Narrow
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {q r s : Space p 4}
  {f g k : Space p 4 → ZMod p} {c : ι → ZMod p}

theorem two_drop (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (af : ∃ a : ZMod p, ∃ u : Space p 4, ∀ x, f x = a + ∑ j, u j * x j)
    (ag : ∃ a : ZMod p, ∃ u : Space p 4, ∀ x, g x = a + ∑ j, u j * x j)
    (ak : ∃ a : ZMod p, ∃ u : Space p 4, ∀ x, k x = a + ∑ j, u j * x j)
    (fv : ∀ i, f (v i) = 0) (fq : f q = 0) (fr : f r ≠ 0)
    (gr : g r = 0) (ks : k s = 0) (gq : g q = 1) (kq : k q = 1)
    (det : f r * g s + f s * k r ≠ 0)
    (eg : ∀ L : List (Fin 4), L.length ≤ 2 → ∑ i, c i * g (v i) * mon L (v i) = mon L q)
    (ek : ∀ L : List (Fin 4), L.length ≤ 2 → ∑ i, c i * k (v i) * mon L (v i) = mon L q) :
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
  have ew := drop_quad (v:=v) (q:=q) (w:=w) t eg
  have ez := drop_quad (v:=v) (q:=q) (w:=z) t ek
  have kill : Kills (fun i j => v i (t.succAbove j)) (w-z) 3 := by
    intro l hl
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,ew l (by omega),ez l (by omega),sub_self]
  have ne : w - z ≠ 0 := by
    intro he
    have eq := sub_eq_zero.mp he
    let d (x) := g x - k x
    have ad : ∃ b : ZMod p, ∃ y : Space p 4, ∀ x, d x = b + ∑ j, y j * x j := by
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
#print axioms Zakharov.Lattice.Narrow.two_drop
end Zakharov.Lattice.Narrow
