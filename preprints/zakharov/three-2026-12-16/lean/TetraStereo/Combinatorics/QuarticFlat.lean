import TetraStereo.Combinatorics.ThreeLayer

/-! # Localization of a quartic relation with three extra sites

A relation on a hollow four-dimensional array enlarged by three arbitrary
sites has its old support inside the affine span of the extra sites.
The sites may coincide. No hollow condition on the enlargement is needed.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p d : ℕ} [Fact p.Prime]

/-- A final contraction dropping one more degree forces every weight to vanish. -/
theorem hollow_interpolation {x : ι → Space p d} (hx : Hollow p x)
    {w : ι → ZMod p} (kill : Kills x w ((d : ℤ) + 1)) (i : ι) : w i = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have weak : Kills x w d := fun l hl => kill l (by omega)
  have low := degree_drop (low_iterate weak (p-2)) kill
  have he : (d : ℤ) * ↑(p-1) - ↑(p-2) * d - (d+1) = -1 := by
    rw [show p-1 = p-2+1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  rw [he] at low
  have shift_low : Low (-1) ((shift x w)^[p-1] spike) := by
    rw [show p-1 = p-2+1 by omega,Function.iterate_succ_apply']
    exact low
  have h := (low_const shift_low (by decide) (x i) (x i)).2 (by decide)
  rw [diag hx] at h
  exact eq_zero_of_pow_eq_zero h

variable {v : ι → Space p 4}

/-- A nonzero cubic relation on a hollow array forces affine dimension four. -/
theorem cubic_spans (hv : Hollow p v) {w : ι → ZMod p} (kill : Kills v w 4)
    (i : ι) (nz : w i ≠ 0) {u : Option (Fin 4) → ZMod p}
    (zero : ∀ j, layer_read u (v j) = 0) : u = 0 := by
  by_contra nu
  obtain ⟨k,hk⟩ : ∃ j, u (some j) ≠ 0 := by
    by_contra! hs
    apply nu
    funext j
    cases j with
    | some j => exact hs j
    | none => simpa [layer_read,hs] using zero i
  have hr : Hollow p (fun a => fun j : Fin 3 => v a (k.succAbove j)) := by
    intro a ha
    apply hv a
    have ht (l : Fin 3) : ∑ m, v (a m) (k.succAbove l) = 0 := by
      simpa only [sum_apply,Pi.zero_apply] using congrFun ha l
    have he (m) : ∑ j, u (some j) * v (a m) j = -u none :=
      eq_neg_of_add_eq_zero_right (zero (a m))
    have hz : ∑ j, u (some j) * (∑ m, v (a m) j) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      simp [he,nsmul_eq_mul]
    rw [Fin.sum_univ_succAbove _ k] at hz
    simp only [ht,mul_zero,sum_const_zero,add_zero] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_left hk
    funext l
    simp only [sum_apply,Pi.zero_apply]
    by_cases e : l = k
    · exact e.symm ▸ hzero
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    exact ht j
  apply nz
  refine hollow_interpolation hr ?_ i
  intro l hl
  simpa only [mon,List.map_map,Function.comp_def] using
    kill (l.map k.succAbove) (by simp; omega)

theorem quartic_product {w : ι → ZMod p} (kill : Kills v w 5)
    (u : Option (Fin 4) → ZMod p) :
    Kills v (fun i => w i * layer_read u (v i)) 4 := by
  intro l hl
  have expand (i : ι) :
      w i * layer_read u (v i) * mon l (v i) =
      u none * (w i * mon l (v i)) +
      ∑ j, u (some j) * (w i * mon (j :: l) (v i)) := by
    rw [layer_read,mul_add,add_mul,mul_sum,sum_mul]
    simp only [mon,List.map_cons,List.prod_cons]
    ring_nf
  simp only [expand,sum_add_distrib,←mul_sum,kill l (by omega),mul_zero,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [←mul_sum,kill (j :: l) (by simp; omega),mul_zero]

theorem quartic_flat {z : Fin 3 → Space p 4} {w : ι ⊕ Fin 3 → ZMod p}
    (hv : Hollow p v) (kill : Kills (Sum.elim v z) w 5)
    (i : ι) (nz : w (.inl i) ≠ 0)
    (u : Option (Fin 4) → ZMod p) (hz : ∀ y, layer_read u (z y) = 0) :
    layer_read u (v i) = 0 := by
  have mul (t : Option (Fin 4) → ZMod p) (ht : ∀ y, layer_read t (z y) = 0) :
      Kills v (fun a => w (.inl a) * layer_read t (v a)) 4 := by
    intro l hl
    simpa [Fintype.sum_sum_type,ht] using quartic_product kill t l hl
  by_contra ne
  have pivot := mul_ne_zero nz ne
  have full (a : ι) : w (.inl a) ≠ 0 := by
    intro h
    exact pivot (unique_zero hv (mul u hz) (a := a) (by simp [h]) i)
  obtain ⟨t,nt,zero⟩ := four_zero_form
    (fun a : Option (Fin 3) => a.elim (v i) z) univ (by simp)
  have htz (y) : layer_read t (z y) = 0 := zero (some y) (mem_univ _)
  have hti : layer_read t (v i) = 0 := zero none (mem_univ _)
  apply nt
  refine cubic_spans hv (mul u hz) i pivot ?_
  intro a
  exact (mul_eq_zero.mp (unique_zero hv (mul t htz) (a := i) (by simp [hti]) a)).resolve_left
    (full a)

assert_kernel_only hollow_interpolation
assert_kernel_only cubic_spans
assert_kernel_only quartic_flat
#print axioms Zakharov.Lattice.quartic_flat
end Zakharov.Lattice
