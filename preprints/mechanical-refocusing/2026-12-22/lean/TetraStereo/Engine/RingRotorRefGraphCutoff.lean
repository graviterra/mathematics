import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphWeights

/-! # Finite spectral cutoff for bipartite rivals with point masses -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
variable {p : ι → Stretch} {Ω : Type}
variable {C : ι → Y →L[ℝ] Y}

namespace Graph

/-- The cap is fixed before choosing the rival. It bounds all eigenvalues,
including ones with no common eigenvector between the two mechanisms. -/
theorem uniform {B : Bipartite Ω J} (m : MassGram B) (ha : ∃ a, 0 < (p a).rest)
    (hl : h ∈ L) (hn : h ≠ 0) :
    ∃ R : ℝ, ∀ C : ι → Y →L[ℝ] Y, (∀ i, (C i).toLinearMap.IsSymmetric) →
      (∀ x, load J C x ∈ quiet (Stretch.stiffness J p) (Stretch.test J p) L) →
      Allowed (Stretch.stiffness J p) (Stretch.test J p) L
        (Stretch.stiffness J p + -load J C) (spectrum L) →
      ∀ d : X, ⟪d,d⟫_ℝ = 1 → ∀ a : ℝ, (Stretch.stiffness J p + -load J C) d = a • d →
      -a ≤ R := by
  obtain ⟨e,he⟩ := ha
  choose R hnR hR using each B m hl hn he
  refine ⟨∑ i, R i * ‖J i‖^2,?_⟩
  intro C hc hq spec d hu a hd
  have pos (x : X) : 0 ≤ ∑ i, edge p C i (J i x) := by
    rw [quadratic_form]
    exact neg_nonneg.mpr (sign hl hn hc hq spec x)
  have norm : ‖d‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hu
    nlinarith [norm_nonneg d]
  have hv := quadratic_form (J := J) (p := p) (C := C) d
  rw [hd,real_inner_smul_right,hu,mul_one] at hv
  rw [← hv]
  apply Finset.sum_le_sum
  intro i _
  have le := (J i).le_opNorm d
  rw [norm,mul_one] at le
  exact (hR i C hq pos _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) le 2) (hnR i))

theorem finite (hp : 0 < τ) (R : ℝ) (b : Bool) : (lattice τ b ∩ Iic R).Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((R + 1) * τ / Real.pi)
  apply ((Set.finite_Icc (0 : ℤ) n).image (fun m : ℤ => ((m : ℝ) * Real.pi / τ)^2)).subset
  rintro a ⟨⟨m,hm,_,rfl⟩,he⟩
  refine ⟨m,⟨hm.le,?_⟩,rfl⟩
  change ((m : ℝ) * Real.pi / τ)^2 ≤ R at he
  have h : (m : ℝ) * Real.pi / τ ≤ R + 1 := by
    nlinarith [sq_nonneg ((m : ℝ) * Real.pi / τ - 1/2)]
  have ht := (le_div_iff₀ Real.pi_pos).mpr ((div_le_iff₀ hp).mp h)
  exact_mod_cast (ht.trans hn.le)

theorem truncate {B : Bipartite Ω J} (m : MassGram B) (ha : ∃ a, 0 < (p a).rest)
    (hl : h ∈ L) (hn : h ≠ 0) :
    ∃ R : ℝ, Feasible J p L (spectrum L) ↔
      Feasible J p L (fun b => spectrum L b ∩ Iic R) := by
  obtain ⟨R,hR⟩ := uniform m ha hl hn
  refine ⟨R,?_⟩
  constructor
  · rintro ⟨C,hc,ne,hq,spec⟩
    refine ⟨C,hc,ne,hq,fun b => ⟨(spec b).1,?_⟩⟩
    intro d hd hu a he
    exact ⟨(spec b).2 d hd hu a he,hR C hc hq spec d hu a he⟩
  · rintro ⟨C,hc,ne,hq,spec⟩
    refine ⟨C,hc,ne,hq,fun b => ⟨(spec b).1,?_⟩⟩
    intro d hd hu a he
    exact ((spec b).2 d hd hu a he).1

/-- Exact finite spectral test whenever the common duration grid is specified. -/
theorem finite_criterion {B : Bipartite Ω J} (m : MassGram B)
    (ha : ∃ a, 0 < (p a).rest) (hl : h ∈ L) (hn : h ≠ 0) (hp : 0 < τ) (g : grid L τ) :
    ∃ R : ℝ, (∀ b, (lattice τ b ∩ Iic R).Finite) ∧
      (Rival J p L ↔ Feasible J p L (fun b => lattice τ b ∩ Iic R)) := by
  obtain ⟨R,he⟩ := truncate m ha hl hn
  refine ⟨R,finite hp R,?_⟩
  rw [criterion B ha hl hn,he,spectrum_eq g hp]

assert_kernel_only uniform
assert_kernel_only finite
assert_kernel_only truncate
assert_kernel_only finite_criterion
end Graph
end TetraStereo.Engine.RingSaddle.Passage
end
