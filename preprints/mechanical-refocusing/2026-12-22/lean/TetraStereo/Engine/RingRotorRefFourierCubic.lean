import TetraStereo.Engine.RingRotorRefFourierSquare

/-!
# Projection of the differentiated cubic force for arbitrary transverse input
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus MassCycle MassCycle.Square Sharp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {y : Y} {p q : RingData} {r n : ℕ}

omit [FiniteDimensional ℝ Y] in
theorem layer_deriv {f : ℝ → Y} {d : Y} {c : ℝ} (hy : ‖y‖ = 1)
    (ha : f 0 = c • y) (hd : HasDerivAt f d 0) :
    HasDerivAt (fun s => ⟪y,((-1/2:ℝ)*1*(‖f s‖^2)^(0+1)) • f s⟫_ℝ)
      (-3/2*c^2*⟪y,d⟫_ℝ) 0 := by
  have a := (innerSL ℝ y).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have e := (hd.norm_sq.const_mul ((-1/2:ℝ)*1)).mul a
  simp only [real_inner_smul_right,innerSL_apply_apply,Nat.zero_add,pow_one,Function.comp_def] at e ⊢
  convert e using 1
  rw [ha,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hy,norm_smul,
    hy,Real.norm_eq_abs,mul_one |c|,sq_abs]
  ring

theorem projected (y : Y) (x : Positions 4 Y) :
    obs y (forceN 0 (fun _ => 1) x) =
      let f := fun i => ⟪y,loadN 0 (fun _ => 1) x i⟫_ℝ
      (f 0-f 1+(f 2-f 3))/2 := by
  simp only [obs_eq,forceN_apply,around,inner_sub_right]
  ring

theorem dg (hy : ‖y‖ = 1)
    (hg : Differentiable ℝ (forceN (Y := Y) 0 (fun _ => 1))) (s : ℝ) (v : Positions 4 Y) :
    obs y (fderiv ℝ (forceN 0 (fun _ => 1)) (s • A y) v) = -12*s^2*obs y v := by
  let z := fun t : ℝ => s • A y + t • v
  let f := fun i t => ⟪y,loadN 0 (fun _ => 1) (z t) i⟫_ℝ
  have a : HasDerivAt z v 0 := by
    simpa [z] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (s • A y)
  have l (i : ZMod 4) (c : ℝ) (h : s • A y i - s • A y (i+1) = c • y) :
      HasDerivAt (f i) (-3/2*c^2*⟪y,v i-v (i+1)⟫_ℝ) 0 := by
    have b (j : ZMod 4) : HasDerivAt (fun t => z t j) (v j) 0 :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ZMod 4 => Y) j).hasFDerivAt.comp_hasDerivAt (0:ℝ) a
    simp only [f,loadN,coeff0]
    exact layer_deriv hy (by simpa [z] using h) ((b i).sub (b (i+1)))
  have u := l 0 0 (by simp only [around,a_sites]; module)
  have w := l 1 (2*s) (by simp only [around,a_sites]; module)
  have j := l 2 0 (by simp only [around,a_sites]; module)
  have k := l 3 (-2*s) (by simp only [around,a_sites]; module)
  have p := ((u.sub w).add (j.sub k)).div_const 2
  have e := (obs y).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hg _).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) a (by simp [z] : s • A y = z 0))
  simp only [Function.comp_def,projected] at e
  rw [e.unique p,obs_eq]
  simp only [around,inner_sub_right]
  ring

assert_kernel_only dg
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
