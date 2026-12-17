import TetraStereo.Combinatorics.RatioSpan

/-! # A cubic representation cannot be supported on an affine hyperplane -/
namespace Zakharov.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {q : Space p 4} {w : ι → ZMod p}

def read (b : Space p 4) (x : Space p 4) := ∑ j, b j * x j

theorem Eval.span (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    {b : Space p 4} {c : ZMod p} (zero : ∀ i, w i ≠ 0 → read b (v i) = c) :
    b = 0 := by
  by_contra nz
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nz
  let S := univ.filter fun i => w i ≠ 0
  let V (i : ↥S) := v i.val
  have hs : Hollow p V := fun a ha i j => Subtype.ext (hv (fun s => (a s).val) ha i j)
  have he : Eval V q (fun i => w i.val) := by
    intro l hl
    refine (sum_attach S (fun i => w i * mon l (v i))).trans ?_
    refine (sum_subset (subset_univ S) ?_).trans (hw l hl)
    intro i _ hi
    rw [show w i = 0 from by simpa [S] using hi,zero_mul]
  apply no_projection hs (fun i => fresh i.val) k.succAbove _ he
  intro a ha
  apply hs a
  have ht (l : Fin 3) : ∑ i, V (a i) (k.succAbove l) = 0 := by
    simpa only [sum_apply,Pi.zero_apply] using congrFun ha l
  have ez (i) : ∑ l, b l * V (a i) l = c :=
    zero _ (mem_filter.mp (a i).property).2
  have hz : ∑ l, b l * (∑ i, V (a i) l) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [ez,nsmul_eq_mul]
  rw [Fin.sum_univ_succAbove _ k] at hz
  simp only [ht,mul_zero,sum_const_zero,add_zero] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_left (show b k ≠ 0 from hk)
  funext l
  simp only [sum_apply,Pi.zero_apply]
  by_cases e : l = k
  · exact e.symm ▸ hzero
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
  exact ht j

theorem Eval.sub (hw : Eval v q w) {h : ι → ZMod p} (kill : Kills v h 4)
    (a : ZMod p) : Eval v q (fun i => w i - a * h i) := by
  intro l hl
  simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,hw l hl,kill l (by omega),
    mul_zero,sub_zero]

theorem Eval.ratio_span (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    {h : ι → ZMod p} (kill : Kills v h 4) (a : ZMod p)
    {b : Space p 4} {c : ZMod p}
    (zero : ∀ i, (w i - a * h i) * (read b (v i) - c) = 0) : b = 0 := by
  apply (hw.sub kill a).span hv fresh (c:=c)
  intro i hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp (zero i)).resolve_left hi)

assert_kernel_only Eval.ratio_span
end Zakharov.Ratio
