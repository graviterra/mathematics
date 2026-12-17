import TetraStereo.Combinatorics.RatioFourteenAffine
import TetraStereo.Combinatorics.ThreeLayer

/-! # Four labels determine their own hyperplane

The five affine moment coordinates are a bijective map on weights at
any five labels. Therefore no nonzero affine reading vanishes at five.
-/
namespace Zakharov.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction Lattice
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {q : Space p 4} {w h : ι → ZMod p}

theorem Eval.affine_frame (hw : Eval v q w) (hv : Hollow p v)
    (fresh : ∀ i, v i ≠ q) (kill : Kills v h 4) (ne : h ≠ 0)
    (S : Finset ι) (hs : S.card = 5) {u : Option (Fin 4) → ZMod p}
    (van : ∀ i ∈ S, layer_read u (v i) = 0) : u = 0 := by
  let ext (d : ↥S → ZMod p) (i : ι) := if hi : i ∈ S then d ⟨i,hi⟩ else 0
  let F (d : ↥S → ZMod p) (j : Option (Fin 4)) := ∑ i, ext d i * j.elim 1 (v i)
  have inj : Function.Injective F := by
    intro d e eq
    let a (i) := ext d i - ext e i
    have mom (j : Option (Fin 4)) : ∑ i, a i * j.elim 1 (v i) = 0 := by
      simp only [a,sub_mul,sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun eq j)
    have ka : Kills v a 2 := by
      intro l hl
      cases l with
      | nil => simpa [mon] using mom none
      | cons j l =>
        have e : l = [] := List.length_eq_zero_iff.mp (by simp at hl;omega)
        subst l
        simpa [mon] using mom (some j)
    have zero := hw.affine_five hv fresh kill ne S hs.le ka
      (fun i hi => by simp [a,ext,hi])
    funext i
    simpa [a,ext,i.property,sub_eq_zero] using zero i.val
  have bij := (Fintype.bijective_iff_injective_and_card F).mpr
    ⟨inj,by simp [hs]⟩
  funext k
  obtain ⟨d,eq⟩ := bij.2 (fun j => if j = k then 1 else 0)
  have zero : ∑ i, ext d i * layer_read u (v i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [van i hi,mul_zero]
    simp [ext,hi]
  have ex (i) : ext d i * layer_read u (v i) =
      ∑ j : Option (Fin 4), u j * (ext d i * j.elim 1 (v i)) := by
    simp only [layer_read,mul_add,mul_sum,Fintype.sum_option,Option.elim_none,
      Option.elim_some,mul_one,mul_left_comm (ext d i) (u _),mul_comm (u none)]
  simp_rw [ex] at zero
  rw [sum_comm] at zero
  simp only [←mul_sum] at zero
  change ∑ j, u j * F d j = 0 at zero
  simpa [eq] using zero

theorem Eval.affine_cap (hw : Eval v q w) (hv : Hollow p v)
    (fresh : ∀ i, v i ≠ q) (kill : Kills v h 4) (ne : h ≠ 0)
    (S : Finset ι) {u : Option (Fin 4) → ZMod p} (nu : u ≠ 0)
    (van : ∀ i ∈ S, layer_read u (v i) = 0) : S.card ≤ 4 := by
  by_contra! big
  obtain ⟨T,sub,five⟩ := exists_subset_card_eq (show 5 ≤ S.card by omega)
  exact nu (hw.affine_frame hv fresh kill ne T five (fun i hi => van i (sub hi)))

assert_kernel_only Eval.affine_frame
assert_kernel_only Eval.affine_cap
#print axioms Zakharov.Ratio.Eval.affine_cap
end Zakharov.Ratio
