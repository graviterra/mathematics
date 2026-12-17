import Mathlib.Algebra.BigOperators.Field
import TetraStereo.Combinatorics.WidePatches
import TetraStereo.Combinatorics.ShortMinors

/-! # An integral average lies on a proper flat at every prime

If the differences on its support span, a signed perturbation on the
support cancels the sum of all differences. Adding enough of the original
weights makes the perturbation strictly positive on the entire set.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {S : Finset (Fin n)} {z : Fin 5 → ℤ}

def diffMatrix (b : Fin 5 → Row (Fin n)) (S : Finset (Fin n)) (z : Fin 5 → ℤ) :
    Matrix (Fin 5) (Fin n) ℤ :=
  Matrix.of fun j i => if i ∈ S then b j i - z j else 0

theorem dependent [NeZero n] (ho : HollowImage b) (h : Represents b S z) :
    ¬ LinearIndependent ℝ ((diffMatrix b S z).map (Int.castRingHom ℝ)).row := by
  intro hi
  obtain ⟨θ,nn,mem,mass,eq⟩ := h
  let A := (diffMatrix b S z).map (Int.castRingHom ℝ)
  let d (j : Fin 5) (i : Fin n) : ℝ := (b j i : ℝ) - z j
  have hspan : Submodule.span ℝ (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols,Module.finrank_fintype_fun_eq_card]
    exact hi.rank_matrix
  have hs : (fun j => -∑ i, d j i) ∈ Submodule.span ℝ (Set.range A.col) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hs
  let u (i) := if i ∈ S then a i else 0
  have hu (j) : ∑ i, u i * d j i = -∑ i, d j i := by
    simpa [A,d,u,diffMatrix,Matrix.col,sum_apply,ite_mul,mul_ite] using congrFun ha j
  have ht (j) : ∑ i, θ i * d j i = 0 := by
    simp only [d,mul_sub,sum_sub_distrib,←sum_mul,mass,eq,one_mul,sub_self]
  obtain ⟨i,_,hi'⟩ := univ.exists_max_image (fun i => -a i / θ i) univ_nonempty
  let C := -a i / θ i
  let w (t) := 1 + u t + C * θ t
  have pos (t) : 0 < w t := by
    by_cases e : t ∈ S
    · have le : -a t ≤ C * θ t := (div_le_iff₀ ((mem t).mp e)).mp (hi' t (mem_univ t))
      simp only [w,u,if_pos e]
      linarith
    · have zero := le_antisymm (le_of_not_gt (mt (mem t).mpr e)) (nn t)
      simp [w,u,e,zero]
  have total : 0 < ∑ i, w i := sum_pos (fun i _ => pos i) univ_nonempty
  apply ho (fun i => w i / ∑ t, w t) (fun i => div_pos (pos i) total)
    (by rw [←sum_div,div_self total.ne']) z
  intro j
  have bal : ∑ i, w i * d j i = 0 := by
    simp only [w,add_mul,one_mul,mul_assoc,sum_add_distrib,←mul_sum,ht,hu]
    ring
  simp only [d,mul_sub,sum_sub_distrib,←sum_mul,sub_eq_zero] at bal
  simp only [div_mul_eq_mul_div,←sum_div,bal]
  exact mul_div_cancel_left₀ _ total.ne'

theorem normal [NeZero n] [Fact p.Prime] (ho : HollowImage b) (h : Represents b S z) :
    ∃ u : Fin 5 → ZMod p, (∃ k, u k ≠ 0) ∧
      ∀ i ∈ S, ∑ j, u j * (b j i : ZMod p) = ∑ j, u j * (z j : ZMod p) := by
  let A := diffMatrix b S z
  have dep : ¬LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row := by
    intro hi
    obtain ⟨c,_,hc⟩ := ShortMinors.exists_minor _ hi
    apply dependent ho h
    apply ShortMinors.independent_of_minor _ c
    have cast (K : Type) [Field K] : ((A.submatrix id c).det : K) =
        ((A.map (Int.castRingHom K)).submatrix id c).det :=
      (Int.castRingHom K).map_det _
    change ((A.map (Int.castRingHom ℝ)).submatrix id c).det ≠ 0
    rw [←cast] at hc ⊢
    exact fun he => hc (by rw [Int.cast_eq_zero.mp he, Int.cast_zero])
  rw [Fintype.linearIndependent_iff] at dep
  push_neg at dep
  obtain ⟨u,hu,k,hk⟩ := dep
  refine ⟨u,⟨k,hk⟩,fun i hi => ?_⟩
  simpa [A,diffMatrix,sum_apply,Matrix.row,hi,mul_sub,sum_sub_distrib,sub_eq_zero]
    using congrFun hu i

theorem project [NeZero n] [Fact p.Prime] (ho : HollowImage b) (h : Represents b S z)
    (hv : Hollow p (reduce p (fun i j => b j i))) :
    ∃ r : Fin 4 → Fin 5, Hollow p (fun i : ↥S => fun j => (b (r j) i.val : ZMod p)) := by
  obtain ⟨u,⟨k,hk⟩,hu⟩ := normal (p:=p) ho h
  refine ⟨k.succAbove,?_⟩
  intro a ha s t
  apply Subtype.ext
  apply hv (fun i => (a i).val) _ s t
  have ht (l : Fin 4) : ∑ i, (b (k.succAbove l) (a i).val : ZMod p) = 0 := by
    simpa only [sum_apply,Pi.zero_apply] using congrFun ha l
  have hz : ∑ l, u l * (∑ i, (b l (a i).val : ZMod p)) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [fun i => hu (a i).val (a i).property,nsmul_eq_mul]
  rw [Fin.sum_univ_succAbove _ k] at hz
  simp only [ht, mul_zero, sum_const_zero, add_zero] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_left hk
  funext l
  simp only [sum_apply,Pi.zero_apply,reduce]
  by_cases e : l = k
  · exact e.symm ▸ hzero
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
  exact ht j

assert_kernel_only dependent
assert_kernel_only project
end Zakharov.Lattice
