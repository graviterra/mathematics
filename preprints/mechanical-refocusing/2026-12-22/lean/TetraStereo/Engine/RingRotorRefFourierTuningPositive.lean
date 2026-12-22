import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFourierTuning

/-! # Positive stiffness choices for arbitrary mass factors in D5 -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Tuning

open Real
variable {h M L R U V : ℝ} {ι : Type} [Fintype ι]

/-- For a complete graph take m to be the edge mass product and b to be
the signed product of mass-weighted components of the chosen unit direction. -/
theorem complete (hh : 0 < h) (hM : 0 < M) (m b : ι → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
    let w := π/h * (2*index k+1)
    let v := w+2*(π/h)
    let D := v^2-w^2
    Negative h w ∧ Negative h v ∧ 0 < D ∧
      ∀ i, 0 < w^2*m i/M ∧ 0 < w^2*m i/M - D*b i := by
  obtain ⟨k₀,hk⟩ := threshold (fun i => m i/M) b (fun i => div_pos (hm i) hM)
  refine ⟨k₀,fun k h₁ => ?_⟩
  intro w v D
  obtain ⟨hw,hv,hD,hn⟩ := pair hh k
  refine ⟨hw,hv,hD,fun i => ⟨div_pos (mul_pos (pow_pos hw.1 _) (hm i)) hM, ?_⟩⟩
  rw [sub_pos,mul_div_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self (b i)) hD.le)
    (hk k h₁ w D hD hn i)

/-- Either side can distribute its strictly positive residual among
any nonempty finite collection of exterior vertices. -/
theorem split (α : Type) [Fintype α] [Nonempty α] {w A B : ℝ}
    (hw : 0 < w) (hA : 0 < A) (hB : B ≤ A) :
    ∃ c : α → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i = w^2 - w^2/(2*A)*B := by
  let z := w^2 - w^2/(2*A)*B
  have hz : 0 < z := by
    unfold z
    rw [sub_pos,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => z/Fintype.card α, fun _ => by positivity, ?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (show (Fintype.card α : ℝ)*(z/Fintype.card α) = z from mul_div_cancel₀ z hc.ne')

/-- For a complete bipartite graph, L,R are the two selected mass sums,
U,V the two direction norms and m the cross-edge mass products. -/
theorem bipartite (hh : 0 < h) (hL : 0 < L) (hR : 0 < R) (hU : 0 < U) (hV : 0 < V)
    (m : ι → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
    let s := π/h
    let N := index k
    let w := s*(N^2+1)
    let u := s*(N^2-1-2*N)
    let v := s*(N^2-1+2*N)
    let D := 4*s^2*N*(N^2-1)
    let t := w^2/(2*max L R)
    let δ := D/(U*V)
    Negative h w ∧ Negative h u ∧ Negative h v ∧
    u^2 = w^2-D ∧ v^2 = w^2+D ∧ 0 < δ ∧ δ*(U*V) = D ∧ 0 < t ∧ 0 < t*L ∧ 0 < t*R ∧
      ∀ i, 0 < t*m i - δ ∧ 0 < t*m i + δ := by
  have hA : 0 < max L R := lt_max_iff.mpr (Or.inl hL)
  obtain ⟨k₀,hk⟩ := threshold (fun i => m i/(2*max L R)) (fun _ => (U*V)⁻¹)
    (fun i => div_pos (hm i) (by positivity))
  refine ⟨k₀,fun k h₁ => ?_⟩
  intro s N w u v D t δ
  obtain ⟨hw,hu,hv,hu',hv',hD,hn⟩ := triple hh k
  have ht : 0 < t := div_pos (pow_pos hw.1 _) (by positivity)
  have hd : 0 < δ := div_pos hD (by positivity)
  refine ⟨hw,hu,hv,hu',hv',hd,div_mul_cancel₀ _ (by positivity),ht,
    mul_pos ht hL,mul_pos ht hR,fun i =>
    ⟨?_,add_pos (mul_pos ht (hm i)) hd⟩⟩
  have hb := hk k h₁ w D hD hn i
  rw [abs_of_pos (by positivity), ← div_eq_mul_inv, ← mul_div_assoc] at hb
  unfold δ t
  rw [sub_pos,div_mul_eq_mul_div]
  exact hb

open scoped InnerProductSpace

/-- The checkerboard exchange on two normalized invisible directions,
including the mass factors U,V of the original unnormalized directions. -/
theorem exchange {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (K : X →ₗ[ℝ] X) (a b : X) (w u v δ D : ℝ)
    (ha : ⟪a,a⟫_ℝ = 1) (hb : ⟪b,b⟫_ℝ = 1) (hab : ⟪a,b⟫_ℝ = 0)
    (ka : K a = w^2 • a) (kb : K b = w^2 • b)
    (hδ : δ*(U*V) = D) (hu : u^2 = w^2-D) (hv : v^2 = w^2+D) :
    let P := fun x => K x - δ • (⟪V • b,x⟫_ℝ • (U • a) + ⟪U • a,x⟫_ℝ • (V • b))
    P (a+b) = u^2 • (a+b) ∧ P (a-b) = v^2 • (a-b) ∧
      ∀ x, ⟪a,x⟫_ℝ = 0 → ⟪b,x⟫_ℝ = 0 → P x = K x := by
  intro P
  have hba : ⟪b,a⟫_ℝ = 0 := (real_inner_comm a b).trans hab
  refine ⟨?_,?_,?_⟩
  · simp only [P, map_add, ka, kb, real_inner_smul_left, inner_add_right, ha, hb,
      hab, hba, hu, ← hδ]
    module
  · simp only [P, map_sub, ka, kb, real_inner_smul_left, inner_sub_right, ha, hb,
      hab, hba, hv, ← hδ]
    module
  · intro x hx hy
    simp [P,real_inner_smul_left,hx,hy]

/-- A rank-one frequency shift leaves the orthogonal complement unchanged. -/
theorem rank_one {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (K : X →ₗ[ℝ] X) (a : X) (w v : ℝ)
    (ha : ⟪a,a⟫_ℝ = 1) (ka : K a = w^2 • a) :
    let P := fun x => K x + (v^2-w^2) • (⟪a,x⟫_ℝ • a)
    P a = v^2 • a ∧ ∀ x, ⟪a,x⟫_ℝ = 0 → P x = K x := by
  intro P
  constructor
  · simp only [P,ka,ha]
    module
  · intro x hx
    simp [P,hx]

assert_kernel_only rank_one
assert_kernel_only exchange
assert_kernel_only complete
assert_kernel_only split
assert_kernel_only bipartite
end TetraStereo.Engine.RingSaddle.Passage.Tuning
end
