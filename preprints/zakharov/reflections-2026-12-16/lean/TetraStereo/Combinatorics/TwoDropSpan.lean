import TetraStereo.Combinatorics.RatioFive

/-! # Projection of a cubic representation onto a four-flat

Drop a coordinate with a nonzero coefficient in the equation of the flat.
The projected evaluation has full affine span. Consequently any other affine
form vanishing on the weight support must be proportional to that equation.
-/

namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 5} {q : Space p 5} {u : Space p 5} {a : ZMod p}
  {w : ι → ZMod p} {t : Fin 5}

omit [Fact p.Prime] in
/-- Drop one coordinate in all three inputs of the cubic evaluation test. -/
theorem drop_cubic (t : Fin 5)
    (he : ∀ L : List (Fin 5), L.length ≤ 3 → ∑ i, w i * mon L (v i) = mon L q) :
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
    have hs (l : Fin 4) : ∑ i, v (b i) (t.succAbove l) = 0 := by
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
    have hs (l : Fin 4) : v i (t.succAbove l) = q (t.succAbove l) := congrFun he l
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

theorem drop_span {f d : Space p 5 → ZMod p}
    (hv : Hollow p (fun i j => v i (t.succAbove j)))
    (fresh : ∀ i, (fun j => v i (t.succAbove j)) ≠ (fun j => q (t.succAbove j)))
    (hw : Ratio.Eval (fun i j => v i (t.succAbove j)) (fun j => q (t.succAbove j)) w)
    (af : ∀ x, f x = a + ∑ j, u j * x j)
    (ad : ∃ b : ZMod p, ∃ y : Space p 5, ∀ x, d x = b + ∑ j, y j * x j)
    (fv : ∀ i, f (v i) = 0) (fq : f q = 0) (dq : d q = 0)
    (dv : ∀ i, w i ≠ 0 → d (v i) = 0) :
    ∃ z : ZMod p, ∀ x, u t * d x = z * f x := by
  obtain ⟨b,y,ad⟩ := ad
  let C := u t * b - y t * a
  let B (l : Fin 4) := u t * y (t.succAbove l) - y t * u (t.succAbove l)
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
assert_kernel_only drop_cubic
assert_kernel_only drop_span
end Zakharov.Lattice
