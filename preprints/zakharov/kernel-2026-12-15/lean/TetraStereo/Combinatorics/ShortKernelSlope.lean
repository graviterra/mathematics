import TetraStereo.Combinatorics.ShortLastSix

/-! # Uniqueness of transverse affine readings on three labels

If two readings at a site have different slopes, the common values
force the labels onto an affine line. Deleting a transverse coordinate
would then produce three hollow labels in dimension one.
-/
namespace Zakharov.Last
open Finset EmptySimplexPacking
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private theorem transverse {X : Fin 3 → Fin 2 → ZMod p} (h : Hollow p X)
    {w : Fin 2 → ZMod p} {r : ZMod p} (hw : ∀ i, ∑ l, w l * X i l = r)
    (k : Fin 2) : w k = 0 := by
  by_contra hk
  have lower : 3 ∈ wSizes p 1 := by
    refine ⟨fun i j => X i (k.succAbove j),?_⟩
    intro a ha
    apply h a
    have ht (l : Fin 1) : ∑ i, X (a i) (k.succAbove l) = 0 := by
      simpa only [sum_apply,Pi.zero_apply] using congrFun ha l
    have hz : ∑ l, w l * (∑ i, X (a i) l) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      simp [hw,nsmul_eq_mul]
    rw [Fin.sum_univ_succAbove _ k] at hz
    simp only [ht,mul_zero,sum_const_zero,add_zero] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_left hk
    funext l
    simp only [sum_apply,Pi.zero_apply]
    by_cases eq : l = k
    · exact eq.symm ▸ hzero
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
    exact ht j
  have le := (Short.wSizes_iff Fact.out).mp lower
  rw [one] at le
  exact absurd le (by decide)

theorem slope {Y : Configuration (Fin 48) 3} {Z : Fin 48 → Fin 2 → ZMod p}
    (h : Hollow p (fun i => Fin.append (Z i) (fun j => (Y i j : ZMod p))))
    {a : Ten.Point} (mass : Cover.pop Y a = 3) {c d : ZMod p} {u v : Fin 2 → ZMod p}
    (he : ∀ i, Y i = a → c + ∑ j, u j * Z i j = d + ∑ j, v j * Z i j) :
    u = v ∧ c = d := by
  let S := univ.filter fun i => Y i = a
  let g : Fin 3 ≃ ↥S := (finCongr mass.symm).trans S.equivFin.symm
  have fixed (i) : Y (g i).val = a := (mem_filter.mp (g i).property).2
  have hh : Hollow p (fun i => Z (g i).val) := by
    intro f hf s t
    apply g.injective
    apply Subtype.ext
    apply h (fun i => (g (f i)).val) _ s t
    funext l
    cases l using Fin.addCases with
    | left l => simpa [sum_apply] using congrFun hf l
    | right l => simp [sum_apply,fixed,nsmul_eq_mul]
  have hw (i) : ∑ j, (u j - v j) * Z (g i).val j = d - c := by
    simp only [sub_mul,sum_sub_distrib]
    linear_combination he _ (fixed i)
  have eq : u = v := funext fun k => sub_eq_zero.mp
    (transverse hh (w:=fun j => u j - v j) hw k)
  refine ⟨eq,?_⟩
  subst v
  exact add_right_cancel (he _ (fixed 0))

assert_kernel_only slope
end Zakharov.Last
