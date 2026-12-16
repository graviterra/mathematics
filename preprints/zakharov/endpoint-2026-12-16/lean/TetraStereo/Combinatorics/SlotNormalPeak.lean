import TetraStereo.Combinatorics.SlotNormalSeparate
import TetraStereo.Combinatorics.CubicThreeNormals

/-! # One nonnegative affine normal for the entire complement of a peak

Differences from a full marker inside the peak span a rational subspace.
A positive combination of outside differences in that subspace would
give a signed escape from the maximal support, which is impossible.
-/
namespace Zakharov.Lattice
open Finset Family
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F : Finset (Fin n)} {q : Fin 5 → ℤ}

theorem peak_no_sum (hf : Peak b F) (hq : Represents b F q) :
    NoPositiveSum (fun i => offset (fun j => b j i) q) (univ.filter (· ∉ F))
      (Submodule.span ℚ (Set.range (flatGen b F q))) := by
  intro a nn pos mem
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  let w (i : Fin n) : ℚ := (if i ∉ F then a i else 0) - (if i ∈ F then u i else 0)
  apply no_escape hf hq (fun i => (w i : ℝ))
  · intro i hi
    have h := nn i (mem_filter.mpr ⟨mem_univ i,hi⟩)
    simpa [w,hi] using h
  · obtain ⟨i,hi,hp⟩ := pos
    have off := (mem_filter.mp hi).2
    exact ⟨i,off,by simpa [w,off] using hp⟩
  intro j
  have bal : ∑ i, w i * ((b j i : ℚ) - q j) = 0 := by
    rw [sum_filter] at hu
    have e := congrFun hu j
    simp only [flatGen,offset,sum_apply,Pi.smul_apply,ite_apply,Pi.zero_apply,smul_eq_mul,
      mul_ite,mul_zero] at e
    simp only [w,sub_mul,sum_sub_distrib,ite_mul,zero_mul]
    exact sub_eq_zero.mpr e.symm
  simpa using congrArg (fun t : ℚ => (t : ℝ)) bal

private theorem read_offset (u : Module.Dual ℚ (Fin 5 → ℚ)) (q : Fin 5 → ℤ) :
    ∃ f : Form5, ∀ x, valueAt x f = u (offset x q) := by
  let e (j : Fin 5) (l : Fin 5) : ℚ := if l = j then 1 else 0
  let c (j) := u (e j)
  have coord (y : Fin 5 → ℚ) : u y = ∑ j, c j * y j := by
    have eq : ∑ j, y j • e j = y := by
      funext l
      simp [e,sum_apply]
    calc
      u y = u (∑ j, y j • e j) := congrArg u eq.symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,c,mul_comm]
  refine ⟨fun l => l.elim (-(∑ j, c j * q j)) c,fun x => ?_⟩
  change -(∑ j, c j * q j) + ∑ j, c j * x j = _
  rw [coord]
  simp only [offset,mul_sub,sum_sub_distrib]
  rw [sub_eq_neg_add]

theorem peak_positive (hf : Peak b F) :
    ∃ f : Form5, (∀ i ∈ F, valueAt (fun l => b l i) f = 0) ∧
      ∀ i ∉ F, 0 < valueAt (fun l => b l i) f := by
  obtain ⟨q,hq⟩ := hf.1
  obtain ⟨u,hu,pos⟩ := strict_cone _ _ _ (peak_no_sum hf hq)
  obtain ⟨f,eq⟩ := read_offset u q
  refine ⟨f,fun i hi => ?_,fun i hi => ?_⟩
  · rw [eq]
    apply (Submodule.mem_dualAnnihilator u).mp hu
    exact Submodule.subset_span ⟨i,by simp [flatGen,hi]⟩
  rw [eq]
  exact pos i (mem_filter.mpr ⟨mem_univ i,hi⟩)

assert_kernel_only peak_no_sum
assert_kernel_only peak_positive
#print axioms Zakharov.Lattice.peak_positive
end Zakharov.Lattice
