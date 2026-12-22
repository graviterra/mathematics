import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessResult
import TetraStereo.Engine.RingRotorRefWeightTuning

/-! # An explicit discriminant and a positive simple-spectrum witness -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

def translation (v : Ω) := (B.c v)⁻¹

omit [Fintype ι] [DecidableEq ι] in
theorem translate (i : ι) : B.vec i ⬝ᵥ B.translation = 0 := by
  rw [dot_vec,translation,translation,mul_inv_cancel₀ (B.pos _).ne',
    mul_inv_cancel₀ (B.pos _).ne',sub_self]

omit [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] in
theorem translation_ne [Nonempty Ω] : B.translation ≠ 0 := by
  intro e
  obtain ⟨v⟩ : Nonempty Ω := inferInstance
  exact inv_ne_zero (B.pos v).ne' (congrFun e v)

theorem simple_witness [Nonempty Ω] (h : B.Joined Finset.univ) :
    ∃ w, (∀ i, 0 < w i) ∧ Function.Injective (spectrumOf B.vec w) ∧
      PairRank (profiles (degree Ω) B.vec w) := by
  obtain ⟨a,ha⟩ := B.independent h
  obtain ⟨w,d,m,hw,hr,hd,hm,_,e⟩ :=
    tuned (u := B.vec) (a := a) B.translation_ne B.translate ha (B.witness h)
  refine ⟨w,hw,?_,hr⟩
  rw [e]
  exact squares_injective (by positivity) hm

def discriminant : MvPolynomial ι ℝ :=
  let M := stiffness (fun i j => MvPolynomial.C (B.vec i j)) MvPolynomial.X
  (Matrix.of fun p q : Fin (Fintype.card Ω) => Matrix.trace (M^(p.val + q.val))).det

omit [DecidableEq ι] in
theorem discriminant_iff (w : ι → ℝ) :
    MvPolynomial.eval w B.discriminant ≠ 0 ↔ Function.Injective (spectrumOf B.vec w) := by
  let e := (Fintype.equivFin Ω).symm
  let v := spectrumOf B.vec w ∘ e
  let V := Matrix.vandermonde v
  have eq : MvPolynomial.eval w B.discriminant = (Vᵀ * V).det := by
    unfold discriminant
    dsimp only
    rw [RingHom.map_det]
    congr 1
    ext i j
    change MvPolynomial.eval w (Matrix.trace (stiffness (fun i j => MvPolynomial.C (B.vec i j))
      MvPolynomial.X ^ (i.val + j.val))) = _
    rw [AddMonoidHom.map_trace,Matrix.map_pow,map_stiffness]
    simp only [MvPolynomial.eval_C,MvPolynomial.eval_X]
    rw [trace_pow_hermitian (stiffness_selfadjoint _ _),← Equiv.sum_comp e,mul_apply]
    simp only [V,transpose_apply,vandermonde_apply,v,Function.comp_apply,spectrumOf,pow_add]
  rw [eq,det_mul,det_transpose,mul_ne_zero_iff,and_self]
  change (vandermonde v).det ≠ 0 ↔ _
  rw [det_vandermonde_ne_zero_iff]
  exact ⟨fun h i j eq => e.symm.injective (h (by simpa [v] using eq)),
    fun h => h.comp e.injective⟩

assert_kernel_only translation
assert_kernel_only translate
assert_kernel_only translation_ne
assert_kernel_only simple_witness
assert_kernel_only discriminant
assert_kernel_only discriminant_iff
end TetraStereo.Engine.RingSaddle.Passage.Network
end
