import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphAlias

/-! # The vector-valued two-mode exchange and rest-length rescaling -/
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

namespace ExchangeLaw
variable {w u v a b δ Δ : ℝ}

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem paired (r : Split F U A T) (s : Split G V P D)
    (hw : Tuning.Negative h w) (hu : Tuning.Negative h u) (hv : Tuning.Negative h v)
    (e : u^2 = w^2-Δ) (f : v^2 = w^2+Δ) (t : δ * (a*b) = Δ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (l g : Y → X)
    (ne : ∃ y, g y ≠ 0)
    (dark : ∀ z, T (l z) = 0 ∧ T (g z) = 0 ∧ D (l z) = 0 ∧ D (g z) = 0)
    (base : ∀ z, A (l z) = -(w^2) • l z ∧ A (g z) = -(w^2) • g z)
    (cross : ∀ z, P (l z) - A (l z) = (δ*a^2) • g z ∧ P (g z) - A (g z) = (δ*b^2) • l z)
    (diff : ∀ x, G x - F x = P x - A x)
    (span : ∀ x, ∃ y z, P x - A x = l y + g z) :
    F ≠ G ∧ observation F {h} = observation G {h} := by
  constructor
  · intro eq
    obtain ⟨z,hz⟩ := ne
    have k := diff (l z)
    rw [eq,sub_self,(cross z).1] at k
    exact smul_ne_zero (mul_pos hd (pow_pos ha 2)).ne' hz k.symm
  apply common r s
  let W := shared A T P D h
  have both (z : Y) : l z ∈ W ∧ g z ∈ W := by
    obtain ⟨x,y,p,q⟩ := dark z
    obtain ⟨k,j⟩ := base z
    have i := (sub_eq_iff_eq_add.mp (cross z).1)
    have m := (sub_eq_iff_eq_add.mp (cross z).2)
    have plus : b • l z + a • g z ∈ W := by
      apply Submodule.subset_span
      refine ⟨⟨by simp [x,y],w,hw,?_⟩,⟨by simp [p,q],u,hu,?_⟩⟩
      · rw [map_add,map_smul,map_smul,k,j]; module
      · rw [map_add,map_smul,map_smul,i,m,k,j,e,← t]; module
    have minus : b • l z - a • g z ∈ W := by
      apply Submodule.subset_span
      refine ⟨⟨by simp [x,y],w,hw,?_⟩,⟨by simp [p,q],v,hv,?_⟩⟩
      · rw [map_sub,map_smul,map_smul,k,j]; module
      · rw [map_sub,map_smul,map_smul,i,m,k,j,f,← t]; module
    constructor
    · have e₁ := W.add_mem plus minus
      rw [show b • l z + a • g z + (b • l z - a • g z) = (2*b) • l z by module] at e₁
      exact (W.smul_mem_iff (by positivity : 2*b ≠ 0)).mp e₁
    · have e₁ := W.sub_mem plus minus
      rw [show b • l z + a • g z - (b • l z - a • g z) = (2*a) • g z by module] at e₁
      exact (W.smul_mem_iff (by positivity : 2*a ≠ 0)).mp e₁
  intro x
  obtain ⟨y,z,eq⟩ := span x
  rw [← neg_sub,diff,eq]
  exact W.neg_mem (W.add_mem (both y).1 (both z).2)

def adjust (p : Stretch) (k : ℝ) (hk : 0 < k) : Stretch where
  k := k
  rest := p.k * p.rest / k
  a := p.a
  hk := hk
  hr := div_nonneg (mul_nonneg p.hk.le p.hr) hk.le
  ha := p.ha

theorem pattern (p : Stretch) (k : ℝ) (hk : 0 < k) :
    0 < (adjust p k hk).rest ↔ 0 < p.rest := by
  rw [adjust]
  exact (div_pos_iff_of_pos_right hk).trans (mul_pos_iff_of_pos_left p.hk)

theorem amplitude (p : Stretch) (k : ℝ) (hk : 0 < k) :
    (adjust p k hk).k * (adjust p k hk).rest = p.k*p.rest := mul_div_cancel₀ _ hk.ne'

theorem difference (p : ι → Stretch) (k j : ι → ℝ) (hk : ∀ i, 0 < k i) (hj : ∀ i, 0 < j i)
    (x : X) : Stretch.force J (fun i => adjust (p i) (j i) (hj i)) x -
      Stretch.force J (fun i => adjust (p i) (k i) (hk i)) x =
        linearBonds J j x - linearBonds J k x := by
  simp only [Stretch.force,linearBonds_apply,assembled,Stretch.pull,amplitude,
    ← Finset.sum_sub_distrib,← map_sub]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (adjust (p i) (j i) (hj i)).radius (J i x) =
      (adjust (p i) (k i) (hk i)).radius (J i x) from rfl,add_sub_add_right_eq_sub]
  rfl

assert_kernel_only paired
assert_kernel_only adjust
assert_kernel_only pattern
assert_kernel_only amplitude
assert_kernel_only difference
end ExchangeLaw
end TetraStereo.Engine.RingSaddle.Passage
end
