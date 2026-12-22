import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMultiBound
import TetraStereo.Engine.RingRotorRefMultiBalance
import TetraStereo.Engine.RingRotorRefFifthMoment

/-! # Testing a mixture on individual bonds and on visible eigenvectors -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I : ι → Finset ℝ} {e : ι → ℝ → Bond X Y} {H : X →L[ℝ] X}
    {K : ι → Finset ℝ} {f : ι → ℝ → Bond X Y} {P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y}


abbrev det (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) :=
  detector (Finset.univ.sigma I) (fun p => e p.1 p.2)

theorem Valid.dark (he : Valid J I e) {x : X} (hx : det I e x = 0)
    (i : ι) (u : ℝ) (hu : u ∈ I i) : J i x = 0 := by
  rw [← (he i u hu).1]
  exact (detector_iff _ _).mp hx ⟨i,u⟩ (by simp [hu])

theorem tail_perp {d : X} (hd : det I e d = 0) (j : ℕ) (x : X) :
    ⟪tail I e j 0 x, d⟫_ℝ = 0 := by
  simp only [tail,sum_inner,atom,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u hu => ?_
  have hh : (e i u).J d = 0 := (detector_iff _ _).mp hd ⟨i,u⟩ (by simp [hu])
  rw [hh,inner_zero_right,mul_zero]

theorem lower_mom [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f) {W : Submodule ℝ X}
    (hw : ∀ d ∈ W, det I e d = 0 ∧ det K f d = 0)
    (j : ℕ) (hd : ∀ x, delta I e H K f P (j+1) 0 x ∈ W) :
    ∀ i, mom I e i j = mom K f i j := by
  classical
  have eq (x : X) : tail I e j 0 x = tail K f j 0 x := by
    change ∀ x, tail I e j 0 x - tail K f j 0 x ∈ W at hd
    obtain ⟨a,b⟩ := hw _ (hd x)
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,tail_perp a j x,tail_perp b j x,sub_zero]
  have q := p.coefficients (I := Finset.univ) (I' := Finset.univ) (m := 2*(j+1))
    (a := fun i => coeff j * mom I e i j) (b := fun i => coeff j * mom K f i j) (by
      intro x y
      have a := eq x
      rw [he.read,hf.read] at a
      simpa only [sum_inner, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
        pow_mul, mul_assoc] using congrArg (fun z => ⟪z,y⟫_ℝ) a)
  intro i
  apply mul_left_cancel₀ (coeff_ne j)
  simpa using q i


theorem top_test (he : Valid J I e) (hf : Valid J K f) (j : ℕ)
    (hs : ∀ i, mom I e i j ≤ mom K f i j) {z : X}
    (hz : ⟪z,delta I e H K f P (j+1) 0 z⟫_ℝ = 0) (i : ι) (hi : J i z ≠ 0) :
    mom I e i j = mom K f i j := by
  rw [delta_read he hf] at hz
  simp only [inner_sum,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, mul_assoc, ← Finset.mul_sum] at hz
  have hp (k : ι) (_ : k ∈ Finset.univ) :
      (mom I e k j - mom K f k j) * ((‖J k z‖^2)^(j+1) * ‖J k z‖^2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hs k)) (by positivity)
  have hh := (Finset.sum_eq_zero_iff_of_nonpos hp).mp
    ((mul_eq_zero.mp hz).resolve_left (coeff_ne j)) i (Finset.mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by positivity))

/-- A common sign for the first possible unmatched moment is sufficient.
Only pairs on which all lower moments agree need this implication. -/
def Oriented (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y)
    (K : ι → Finset ℝ) (f : ι → ℝ → Bond X Y) (n : ℕ) : Prop :=
  ∀ i, (∀ j < n, mom I e i j = mom K f i j) →
    (∀ u, mass I e i u = mass K f i u) ∨ mom I e i n < mom K f i n

theorem recover [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f) {n : ℕ}
    (hr : Oriented I e K f n)
    {W : Submodule ℝ X} (hw : ∀ d ∈ W, det I e d = 0 ∧ det K f d = 0)
    (hd : ∀ j < n, ∀ x, delta I e H K f P (j+1) 0 x ∈ W)
    (ht : ∀ i, (∀ d ∈ W, J i d = 0) → (∃ d, J i d ≠ 0) →
      ∃ z, J i z ≠ 0 ∧ ⟪z,delta I e H K f P (n+1) 0 z⟫_ℝ = 0) : Same I e K f := by
  have b (i : ι) := hr i (fun j hj => lower_mom p he hf hw j (hd j hj) i)
  have hs (i : ι) : mom I e i n ≤ mom K f i n :=
    (b i).elim (fun h => (equal_mom h _).le) (fun h => h.le)
  apply same_of_mass
  intro i
  rcases b i with a|a
  · exact a
  have ha (d : X) (h : d ∈ W) : J i d = 0 := by
    obtain ⟨h₁,h₂⟩ := hw d h
    by_cases t : (I i).Nonempty
    · exact he.dark h₁ i _ t.choose_spec
    by_cases u : (K i).Nonempty
    · exact hf.dark h₂ i _ u.choose_spec
    simp [mom,ScaleMoments.moment,Finset.not_nonempty_iff_eq_empty.mp t,
      Finset.not_nonempty_iff_eq_empty.mp u] at a
  obtain ⟨v,hv⟩ := exists_ne (0 : Y)
  obtain ⟨x,_,hx,_⟩ := p i v
  obtain ⟨z,hz,q⟩ := ht i ha ⟨x, by rwa [hx]⟩
  exact (a.ne (top_test he hf n hs q i hz)).elim

assert_kernel_only lower_mom
assert_kernel_only top_test
assert_kernel_only recover
end TetraStereo.Engine.RingSaddle.Passage.Multi
end
