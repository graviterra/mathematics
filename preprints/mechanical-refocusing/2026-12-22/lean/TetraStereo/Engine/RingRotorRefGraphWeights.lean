import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphCompression

/-! # Positive Gram rows bound every edge, without a coordinate trace -/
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

variable (B : Bipartite Ω J)

theorem mass_nonneg (a i : ι) (n : ℕ) : 0 ≤ B.weight p a n i := by
  induction n generalizing i with
  | zero => exact B.nonneg _ _
  | succ n ih =>
    rw [Bipartite.weight]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (p j).hk.le (B.nonneg _ _)) (ih j)

include B in
theorem simultaneous (z : Y) : ∃ x, ∀ i, J i x = z := by
  classical
  refine ⟨∑ v ∈ Finset.univ.image B.L, B.move v z,fun i => ?_⟩
  rw [map_sum,Finset.sum_eq_single_of_mem (B.L i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  · rw [B.shift,B.left,one_smul]
  intro v hv h
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  have e : B.s (B.L j) i = 0 := by
    by_contra hn
    exact h ((B.ends _ _ hn).resolve_right (B.apart _ _))
  rw [B.shift,e,zero_smul]

theorem balance (hl : h ∈ L) (hn : h ≠ 0)
    (hq : ∀ x, load J C x ∈ quiet (Stretch.stiffness J p) (Stretch.test J p) L)
    {a : ι} (ha : 0 < (p a).rest) (n : ℕ) (z : Y) :
    ∑ i, B.weight p a n i * edge p C i z =
      (∑ i, B.weight p a n i * (p i).k) * ‖z‖^2 := by
  obtain ⟨x,hx⟩ := simultaneous B z
  have e := hq x
  rw [load_apply] at e
  have r := Incidence.silence (B.rows p hl hn) e (⟨a,ha⟩,n)
  change ∑ i, B.weight p a n i • C i (J i x) = 0 at r
  have s := congrArg (fun v => ⟪z,v⟫_ℝ) r
  simp only [hx,inner_sum,real_inner_smul_right,inner_zero_right] at s
  simp only [edge,mul_add,Finset.sum_add_distrib,s,add_zero,← mul_assoc,Finset.sum_mul]

theorem each (m : MassGram B) (hl : h ∈ L) (hn : h ≠ 0)
    {a : ι} (ha : 0 < (p a).rest) (j : ι) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ C : ι → Y →L[ℝ] Y,
    (∀ x, load J C x ∈ quiet (Stretch.stiffness J p) (Stretch.test J p) L) →
    (∀ x, 0 ≤ ∑ i, edge p C i (J i x)) → ∀ z, edge p C j z ≤ R * ‖z‖^2 := by
  obtain ⟨n,hj⟩ := B.positive p a j
  obtain ⟨t,ht,hh⟩ := control B m j
  have d := mul_pos (p j).hk hj
  have pos := mul_pos d ht
  let U := ∑ i, B.weight p a (n+1) i * (p i).k
  refine ⟨U / ((p j).k * B.weight p a n j * t),div_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (mass_nonneg B a i _) (p i).hk.le) pos.le,?_⟩
  intro C hq hp z
  rw [div_mul_eq_mul_div,le_div_iff₀ pos,mul_comm,← balance B hl hn hq ha]
  have q (k : ι) : 0 ≤ (p k).k * B.weight p a n k * ∑ i, B.gram k i * edge p C i z := by
    obtain ⟨t,_,he⟩ := control B m k
    exact mul_nonneg (mul_nonneg (p k).hk.le (mass_nonneg B a k _)) (he p C hp z).1
  rw [mul_assoc _ t]
  apply le_trans (mul_le_mul_of_nonneg_left (hh p C hp z).2 d.le)
  apply le_trans (Finset.single_le_sum (fun k _ => q k) (Finset.mem_univ j))
  apply le_of_eq
  simp only [Bipartite.weight,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

assert_kernel_only mass_nonneg
assert_kernel_only simultaneous
assert_kernel_only balance
assert_kernel_only each
end Graph
end TetraStereo.Engine.RingSaddle.Passage
end
