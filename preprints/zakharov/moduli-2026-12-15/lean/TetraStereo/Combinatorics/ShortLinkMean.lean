import TetraStereo.Combinatorics.ShortLinkExtreme

/-!
# Finitely many means and additive obstruction lengths

A nonconstant zero sum modulo n has an integral mean in a fixed finite
box. At a given mean, concatenation adds the lengths of such witnesses.
Both statements apply to every modulus, including zero.
-/
namespace Zakharov.Link
open Finset EmptySimplexPacking
variable {r d : ℕ}

def radius (X : Configuration (Fin r) d) : ℤ :=
  ∑ i, ∑ j, |X i j|

abbrev Mean (X : Configuration (Fin r) d) :=
  Fin d → ↥(Finset.Icc (-radius X) (radius X))

def Bad (X : Configuration (Fin r) d) (y : Mean X) (n : ℕ) : Prop :=
  ∃ f : Fin n → Fin r, (∃ i j, f i ≠ f j) ∧
    ∀ j, ∑ i, X (f i) j = (n:ℤ) * (y j).val

theorem bad_iff (X : Configuration (Fin r) d) (n : ℕ) :
    ¬ Hollow n (reduce n X) ↔ ∃ y : Mean X, Bad X y n := by
  constructor
  · intro h
    unfold Hollow at h
    push_neg at h
    obtain ⟨f,hz,i,j,hij⟩ := h
    have pos : 0 < (n:ℤ) := by have := i.isLt; omega
    have div (k : Fin d) : (n:ℤ) ∣ ∑ l, X (f l) k := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sum]
      simpa only [Pi.zero_apply,sum_apply,reduce] using congrFun hz k
    choose y hy using div
    have bounded (k : Fin d) : y k ∈ Icc (-radius X) (radius X) := by
      have ha (l : Fin n) : |X (f l) k| ≤ radius X :=
        (single_le_sum (f:=fun a => |X (f l) a|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans
          (single_le_sum (f:=fun x => ∑ a, |X x a|)
            (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ (f l)))
      have hb : |(n:ℤ) * y k| ≤ n * radius X := by
        rw [← hy]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ _ : Fin n, radius X := sum_le_sum fun l _ => ha l
          _ = _ := by simp
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hb
      exact mem_Icc.mpr (abs_le.mp (le_of_mul_le_mul_left hb pos))
    exact ⟨fun k => ⟨y k,bounded k⟩,f,⟨i,j,hij⟩,hy⟩
  · rintro ⟨y,f,⟨i,j,hij⟩,hy⟩ h
    apply hij
    apply h f _ i j
    funext k
    simp only [sum_apply,Pi.zero_apply,reduce,← Int.cast_sum]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨_,hy k⟩

theorem add_bad (X : Configuration (Fin r) d) (y : Mean X) (a b : ℕ) :
    Bad X y a → Bad X y b → Bad X y (a+b) := by
  rintro ⟨f,⟨i,j,hij⟩,hf⟩ ⟨g,_,hg⟩
  refine ⟨Fin.append f g,⟨Fin.castAdd b i,Fin.castAdd b j,?_⟩,fun k => ?_⟩
  · simpa only [Fin.append_left] using hij
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,hf,hg,Nat.cast_add,add_mul]

assert_kernel_only bad_iff
assert_kernel_only add_bad
end Zakharov.Link
