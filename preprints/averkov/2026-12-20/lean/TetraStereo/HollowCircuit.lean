import TetraStereo.HollowLattice

/-! A geometric certificate using only integral coefficients, an
integral coordinate map and the inequalities on the transformed body.
No assumption on the product of intercepts or the volume is needed.
The existence of such a certificate is a separate geometric question. -/
noncomputable section
namespace Hollow.Simplex
open Set MeasureTheory
variable {n u : ℕ} {P : Set (Vec (n+1))}
variable {T : Vec (n+1) →ₗ[ℝ] Vec (n+1)} {z : Vec (n+1)}

theorem MaximalPoly.circuit (h : MaximalPoly u P) (hu : 0 < u)
    (lat : MapsTo T (lattice _) (lattice _)) (hz : z ∈ lattice _)
    (a : ℕ → ℕ) {p m N : ℕ} (hm : 0 < m) (hp : m ≤ p) (hn : 0 < N)
    (ord : ∀ i, i+1 < n → a (i+1) ≤ a i) (low : ∀ i < n, p ≤ a i)
    (hs : N < (∑ i : Fin n, a i) + p + m) (det : |LinearMap.det T| = m)
    (walls : ∀ y ∈ moved T ((u : ℝ) • z) P, (∀ i, 0 ≤ y i) ∧
      (p : ℝ) * y 0 + ∑ i : Fin n, (a i : ℝ) * y i.succ ≤ (u : ℝ) * N) :
    (n+1).factorial * (volume P).toReal ≤ ((f u n : ℝ)^2 / u) ∧
    ((n+1).factorial * (volume P).toReal = ((f u n : ℝ)^2 / u) →
      |LinearMap.det T| = 1 ∧ T '' lattice _ = lattice _ ∧
        moved T ((u : ℝ) • z) P = exampleBody u n) := by
  have up : (0 : ℝ) < u := by exact_mod_cast hu
  have np : (0 : ℝ) < N := by exact_mod_cast hn
  have pp : (0 : ℝ) < p := by exact_mod_cast hm.trans_le hp
  have ap (i : Fin n) : (0 : ℝ) < a i := by exact_mod_cast (hm.trans_le hp).trans_le (low i i.isLt)
  let L : Vec (n+1) := Fin.cons ((u : ℝ)*N/p) (fun i : Fin n => (u : ℝ)*N/a i)
  let b := fun i => (a i : ℝ) / N
  have lz : L 0 = (u : ℝ)*N/p := rfl
  have ls (i : Fin n) : L i.succ = (u : ℝ)*N/a i := by simp [L]
  have frame : Frame u L b := by
    refine ⟨hu,?_,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [lz]; positivity
      · rw [ls]; exact div_pos (mul_pos up np) (ap j)
    · intro i hi
      exact div_le_div_of_nonneg_right (by exact_mod_cast ord i hi : (a (i+1) : ℝ) ≤ a i) np.le
    · intro i
      rw [ls,lz]
      exact div_le_div_of_nonneg_left (by positivity) pp (by exact_mod_cast low i i.isLt)
    · intro i
      rw [ls]
      have aa := ap i
      unfold b
      field_simp
  apply h.integral_enclosure lat hz frame _ hm hp hn hs det
  · unfold Bary.tail
    rw [← Fin.sum_univ_eq_sum_range b]
    unfold b
    rw [← Finset.sum_div, Nat.cast_sum]
  · rw [lz]
    field_simp
  intro y hy
  obtain ⟨pos,cap⟩ := walls _ hy
  refine ⟨pos,?_⟩
  have eq (x t : ℝ) : x / ((u : ℝ) * N / t) = t * x / ((u : ℝ)*N) := by
    rw [div_div_eq_mul_div,mul_comm x t]
  rw [gauge,Fin.sum_univ_succ,lz]
  simp_rw [ls,eq]
  rw [← Finset.sum_div,← add_div,div_le_iff₀ (mul_pos up np),one_mul]
  exact cap

end Hollow.Simplex
assert_kernel_only Hollow.Simplex.MaximalPoly.circuit
#print axioms Hollow.Simplex.MaximalPoly.circuit
