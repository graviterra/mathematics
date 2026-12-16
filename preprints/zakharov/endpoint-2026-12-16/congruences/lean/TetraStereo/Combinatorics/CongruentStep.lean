import TetraStereo.Combinatorics.SlotContact

/-! # An integral shift along a segment with at least three steps

Moving two steps from the initial endpoint preserves its parity and
leaves it with positive weight in the new representation. Equal residues
modulo three at distinct labels supply such a segment.
-/
namespace Zakharov.Lattice
open Finset Family
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {i j : Fin n}

def LongStep (b : Fin 5 → Row (Fin n)) (i : Fin n) : Prop :=
  ∃ (a : Fin n) (k : ℕ) (d : Fin 5 → ℤ), 3 ≤ k ∧ d ≠ 0 ∧
    ∀ l, b l a = b l i + (k : ℤ) * d l

theorem LongStep.shift (h : LongStep b i) :
    ∃ (A : Finset (Fin n)) (d : Fin 5 → ℤ), i ∈ A ∧ d ≠ 0 ∧
      Represents b A (fun l => b l i + 2 * d l) := by
  obtain ⟨a,k,d,hk,ne,step⟩ := h
  have big : (2 : ℝ) < k := by exact_mod_cast (show 2 < k from hk)
  have pos : (0 : ℝ) < k := lt_trans (by norm_num : (0 : ℝ) < 2) big
  let u := ((k : ℝ) - 2) / k
  let v := (2 : ℝ) / k
  have hu : 0 < u := div_pos (sub_pos.mpr big) pos
  have hv : 0 < v := div_pos (by norm_num) pos
  let w (r : Fin n) := (if r = i then u else 0) + (if r = a then v else 0)
  refine ⟨univ.filter (fun r => 0 < w r),d,?_,ne,w,?_,?_,?_,?_⟩
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [show w i = u + (if i = a then v else 0) by simp [w]]
    exact add_pos_of_pos_of_nonneg hu (by split; exacts [hv.le,le_rfl])
  · intro r
    exact add_nonneg (by split; exacts [hu.le,le_rfl]) (by split; exacts [hv.le,le_rfl])
  · intro r
    simp
  · simp only [w,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    rw [show u + v = 1 by unfold u v; rw [← add_div,sub_add_cancel,div_self pos.ne']]
  intro l
  have eq : (b l a : ℝ) = b l i + (k : ℝ) * d l := by exact_mod_cast step l
  simp only [w,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [eq]
  unfold u v
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff pos.ne']
  push_cast
  ring

theorem LongStep.of_mod_three (hu : UnitConfig (fun i j => b j i)) (ij : i ≠ j)
    (eq : ∀ l, b l i % 3 = b l j % 3) : LongStep b i := by
  let d (l) := b l j / 3 - b l i / 3
  have step (l) : b l j = b l i + ((3 : ℕ) : ℤ) * d l := by
    have := eq l
    unfold d
    omega
  refine ⟨j,3,d,le_rfl,?_,step⟩
  intro zero
  apply ij
  apply Ten.unit_inj hu
  funext l
  simpa [zero] using (step l).symm

assert_kernel_only LongStep.shift
assert_kernel_only LongStep.of_mod_three
#print axioms Zakharov.Lattice.LongStep.shift
#print axioms Zakharov.Lattice.LongStep.of_mod_three
end Zakharov.Lattice
