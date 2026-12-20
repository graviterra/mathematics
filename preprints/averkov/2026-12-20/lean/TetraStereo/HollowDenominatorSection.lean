import TetraStereo.HollowDenominator

/-! Clearing the common denominator of a basic feasible marking simultaneously
clears every integral lift. Coefficients may vanish on a simplex completion. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix
namespace Hollow.Diameter
variable {n : ℕ}

theorem marked_weights {Q : Set (Space n)} (cv : Convex ℝ Q) (cp : IsCompact Q)
    (V : Fin (n+1) → Space n) (lat : ∀ i, V i ∈ Lattice n) (sub : ∀ i, V i ∈ Q)
    (full : (edgeMatrix V).det ≠ 0)
    (o : Space n) (ho : o ∈ Lattice n) (a : Fin (n+1) → ℝ) (nn : ∀ i, 0 ≤ a i)
    (one : ∑ i, a i = 1) (mark : ∑ i, a i • V i = o) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ (n.factorial : ℝ) * volume.real Q ∧
      ∀ i, ∃ b : ℕ, (d:ℝ) * a i = b := by
  obtain ⟨b,m,hm,h⟩ := integral_edge_relation V lat o ho
  have eq (x : Fin n → ℝ) : edgeMatrix V *ᵥ x =
      ∑ i, x i • (V i.succ - V 0) := by
    ext j
    simp [edgeMatrix,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  have e : edgeMatrix V *ᵥ (fun i => a i.succ) = o - V 0 := by
    rw [eq]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul]
    rw [Fin.sum_univ_succ] at mark one
    rw [← mark,show ∑ i : Fin n, a i.succ = 1 - a 0 by linarith,sub_smul,one_smul]
    abel
  have r : (m:ℝ) • (fun i : Fin n => a i.succ) = (fun i => (b i:ℝ)) := by
    apply Matrix.mulVec_injective_of_isUnit
      ((edgeMatrix V).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr full))
    rw [Matrix.mulVec_smul,e,eq,h]
  have z (i : Fin n) : (m:ℝ) * a i.succ = b i := congrFun r i
  have t (i : Fin (n+1)) : ∃ c : ℤ, (m:ℝ) * a i = c := by
    cases i using Fin.cases with
    | succ j => exact ⟨b j,z j⟩
    | zero =>
      refine ⟨m - ∑ j, b j,?_⟩
      rw [Int.cast_sub,Int.cast_sum,← Finset.sum_congr rfl (fun j _ => z j),
        ← Finset.mul_sum]
      rw [Fin.sum_univ_succ] at one
      rw [show ∑ i : Fin n, a i.succ = 1-a 0 by linarith]
      ring
  refine ⟨m.natAbs,Int.natAbs_pos.mpr (by exact_mod_cast (show (m:ℝ) ≠ 0 by rw [hm]; exact full)),?_,?_⟩
  · rw [Nat.cast_natAbs,Int.cast_abs,hm,← simplex_mass]
    exact mul_le_mul_of_nonneg_left (measureReal_mono
      (convexHull_min (range_subset_iff.mpr sub) cv) cp.measure_lt_top.ne) (by positivity)
  intro i
  obtain ⟨c,hc⟩ := t i
  exact ⟨c.natAbs,by rw [Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,
    ← hc,abs_mul,abs_of_nonneg (nn i)]⟩

theorem clear_lift {m d : ℕ} (a : Fin (n+1) → ℝ)
    (h : ∀ i, ∃ b : ℕ, (d:ℝ) * a i = b)
    (L : Fin (n+1) → Space m) (hl : ∀ i, L i ∈ Lattice m) :
    (d:ℝ) • (∑ i, a i • L i) ∈ Lattice m := by
  choose b hb using h
  choose z hz using hl
  refine ⟨fun j => ∑ i, (b i:ℤ) * z i j,?_⟩
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←hz,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,Finset.mul_sum,←mul_assoc,hb]

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.marked_weights
#print axioms Hollow.Diameter.marked_weights
assert_kernel_only Hollow.Diameter.clear_lift
#print axioms Hollow.Diameter.clear_lift

namespace Hollow.Diameter
variable {n : ℕ}

/-- A scalar integral coordinate of the lift strictly above an integer lies
at least one reciprocal normalized volume above it. -/
theorem marked_lift_gap {Q : Set (Space n)} (cv : Convex ℝ Q) (cp : IsCompact Q)
    (V : Fin (n+1) → Space n) (lat : ∀ i, V i ∈ Lattice n) (sub : ∀ i, V i ∈ Q)
    (full : (edgeMatrix V).det ≠ 0)
    (o : Space n) (ho : o ∈ Lattice n) (a : Fin (n+1) → ℝ) (nn : ∀ i, 0 ≤ a i)
    (one : ∑ i, a i = 1) (mark : ∑ i, a i • V i = o)
    (t : Fin (n+1) → ℤ) (r : ℤ) (hr : (r:ℝ) < ∑ i, a i * (t i:ℝ)) :
    (r:ℝ) + 1 / ((n.factorial:ℝ) * volume.real Q) ≤ ∑ i, a i * (t i:ℝ) := by
  obtain ⟨d,hd,hu,h⟩ := marked_weights cv cp V lat sub full o ho a nn one mark
  choose b hb using h
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : (d:ℝ) * ((∑ i, a i * (t i:ℝ)) - r) =
      (((∑ i, (b i:ℤ) * t i) - d*r : ℤ) : ℝ) := by
    simp only [mul_sub,Finset.mul_sum,←mul_assoc,hb,Int.cast_sub,Int.cast_mul,Int.cast_sum,
      Int.cast_natCast]
  have hpos := mul_pos hp (sub_pos.mpr hr)
  rw [he] at hpos
  have hi : (0:ℤ) < (∑ i, (b i:ℤ)*t i) - d*r := by exact_mod_cast hpos
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (hp.trans_le hu),mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hr.le))
  rw [he]
  exact_mod_cast (show (1:ℤ) ≤ (∑ i, (b i:ℤ)*t i) - d*r by omega)

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.marked_lift_gap
#print axioms Hollow.Diameter.marked_lift_gap
