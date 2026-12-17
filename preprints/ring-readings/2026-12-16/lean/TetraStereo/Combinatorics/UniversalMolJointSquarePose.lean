import TetraStereo.Combinatorics.UniversalMolJointSourceStrip
import Mathlib.Analysis.Complex.Basic

/-!
# A square of strict four-cycles with identified boundary poses

The interior parametrizes distinct proper-motion classes. On the
boundary one or both diagonals collapse. Flipping the height there
preserves the proper-motion class. This converts any pair of continuous
invariant readings extending to those collisions into a map subject
to a purely topological obstruction.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
open HexagonStrip HexagonCage Set

noncomputable def armX (z : ℝ × ℝ) := Real.sqrt ((1+z.1)*(1-z.2^2)/2)
noncomputable def armY (z : ℝ × ℝ) := Real.sqrt ((1-z.1)*(1-z.2^2)/2)
noncomputable def squarePose (z : ℝ × ℝ) : Map4 := frame (armX z) (armY z) z.2

theorem squarePose_continuous : Continuous squarePose := by
  have a : Continuous armX := by unfold armX; fun_prop
  have b : Continuous armY := by unfold armY; fun_prop
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro k
  change Continuous (fun z => squarePose z i k)
  fin_cases i <;> fin_cases k <;>
    first | exact a | exact b | exact a.neg | exact b.neg
          | exact (show Continuous (fun z : ℝ × ℝ => z.2) from continuous_snd)
          | exact (show Continuous (fun _ : ℝ × ℝ => (0 : ℝ)) from continuous_const)

def openSquare := Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1
def closedSquare := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

variable {z w : ℝ × ℝ}

private theorem arms (h : z ∈ openSquare) :
    0 < 1-z.2^2 ∧ 0 < armX z ∧ 0 < armY z ∧
      armX z ^ 2 = (1+z.1)*(1-z.2^2)/2 ∧ armY z ^ 2 = (1-z.1)*(1-z.2^2)/2 := by
  have t : 0 < 1-z.2^2 := by nlinarith only [mul_pos (sub_pos.mpr h.2.2) (sub_pos.mpr h.2.1)]
  have x : 0 < (1+z.1)*(1-z.2^2)/2 := half_pos (mul_pos (by linarith only [h.1.1]) t)
  have y : 0 < (1-z.1)*(1-z.2^2)/2 := half_pos (mul_pos (sub_pos.mpr h.1.2) t)
  exact ⟨t,Real.sqrt_pos.mpr x,Real.sqrt_pos.mpr y,Real.sq_sqrt x.le,Real.sq_sqrt y.le⟩

theorem squarePose_spec (h : z ∈ openSquare) :
    Realizes rows (squarePose z) ∧ A (squarePose z) = 4*(armX z)^2 ∧
      B (squarePose z) = 4*(armY z)^2 := by
  obtain ⟨_,x,y,u,v⟩ := arms h
  exact frame_fit x y (z := z.2) (by linarith only [u,v])

theorem squarePose_injective (hz : z ∈ openSquare) (hw : w ∈ openSquare)
    (pr : Proper (squarePose z) (squarePose w)) : z = w := by
  obtain ⟨_,x,y,u,_⟩ := arms hz
  obtain ⟨t,x',y',u',_⟩ := arms hw
  obtain ⟨_,a,b⟩ := squarePose_spec hz
  obtain ⟨_,c,d⟩ := squarePose_spec hw
  have m := ((sameShape_iff 0 _ _).mpr pr).1
  have r : A (squarePose z) = A (squarePose w) := m 0 2
  have s : B (squarePose z) = B (squarePose w) := m 1 3
  have e : armX z = armX w := (sq_eq_sq₀ x.le x'.le).mp (by linarith only [a,c,r])
  have f : armY z = armY w := (sq_eq_sq₀ y.le y'.le).mp (by linarith only [b,d,s])
  have v : vol (squarePose z) = vol (squarePose w) := ((sameShape_iff 0 _ _).mpr pr).2 1 2 3
  unfold squarePose at v
  rw [volume_frame,volume_frame,e,f] at v
  have same : z.2 = w.2 := mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (by norm_num : (-4:ℝ) ≠ 0) x'.ne') y'.ne') v
  refine Prod.ext ?_ same
  rw [e,same] at u
  apply mul_right_cancel₀ t.ne'
  linarith only [u,u']

private theorem flip (x y t : ℝ) (h : x = 0 ∨ y = 0) :
    Proper (frame x y t) (frame x y (-t)) := by
  apply (sameShape_iff 0 _ _).mp
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [frame,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,
        Matrix.cons_val_two]
  intro i j k
  rcases h with rfl|rfl
  · have z (a : ℝ) (r : Fin 4) : frame 0 y a r 0 = 0 := by fin_cases r <;> simp [frame]
    simp [volumeAt,det,z]
  have z (a : ℝ) (r : Fin 4) : frame x 0 a r 1 = 0 := by fin_cases r <;> simp [frame]
  simp [volumeAt,det,z]

theorem squarePose_boundary (x t : ℝ) (h : max |x| |t| = 1) :
    Proper (squarePose (x,t)) (squarePose (x,-t)) := by
  have e : armX (x,-t) = armX (x,t) := by simp [armX]
  have f : armY (x,-t) = armY (x,t) := by simp [armY]
  unfold squarePose
  rw [e,f]
  apply flip
  rcases max_choice |x| |t| with m|m
  · rcases (abs_eq zero_le_one).mp (m.symm.trans h) with rfl|rfl <;> norm_num [armX,armY]
  rcases (abs_eq zero_le_one).mp (m.symm.trans h) with rfl|rfl <;> norm_num [armX,armY]

theorem impossible_on_image
    (obstruction : ∀ F : ℝ × ℝ → ℂ, ContinuousOn F (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) →
      (∀ x y : ℝ, max |x| |y| = 1 → F (x,y) = F (x,-y)) →
      ¬ Set.InjOn F (Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1))
    (f : Map4 → ℂ) (cont : ContinuousOn f (squarePose '' closedSquare))
    (inv : ∀ p q, p ∈ squarePose '' closedSquare → q ∈ squarePose '' closedSquare →
      Proper p q → f p = f q) :
    ¬ ∀ p q, Realizes rows p → Realizes rows q → f p = f q → Proper p q := by
  intro sep
  apply obstruction (f ∘ squarePose)
    (cont.comp squarePose_continuous.continuousOn (mapsTo_image squarePose closedSquare))
  · intro x y h
    have a := (max_le_iff.mp h.le).1
    have b := (max_le_iff.mp h.le).2
    exact inv _ _ ⟨(x,y),⟨abs_le.mp a,abs_le.mp b⟩,rfl⟩
      ⟨(x,-y),⟨abs_le.mp a,abs_le.mp (by simpa using b : |-y| ≤ 1)⟩,rfl⟩ (squarePose_boundary x y h)
  intro z hz w hw e
  exact squarePose_injective hz hw (sep _ _ (squarePose_spec hz).1 (squarePose_spec hw).1 e)

theorem squarePose_closure : squarePose '' closedSquare ⊆ closure (Realizes rows) := by
  have m : MapsTo squarePose openSquare (Realizes rows) := fun _ h => (squarePose_spec h).1
  have k := m.closure squarePose_continuous
  rw [openSquare,closure_prod_eq,closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at k
  exact k.image_subset

/-- Invariance on strict poses and continuity on their closure already
force the boundary identification. No invariance on collisions is assumed. -/
theorem invariant_on_closure (f : Map4 → ℂ) (cont : ContinuousOn f (closure (Realizes rows)))
    (inv : ∀ p q, Realizes rows p → Realizes rows q → Proper p q → f p = f q)
    (p q : Map4) (hp : p ∈ closure (Realizes rows)) (pr : Proper p q) : f p = f q := by
  obtain ⟨R,b,d,e⟩ := pr
  let g : Map4 → Map4 := fun r i => R (r i) + b
  have gc : Continuous g :=
    continuous_pi fun i => (R.continuous.comp (continuous_apply i)).add continuous_const
  have m (r : Map4) : Proper r (g r) := ⟨R,b,d,fun _ => rfl⟩
  have sub : MapsTo g (Realizes rows) (Realizes rows) :=
    fun r h => (Axis.transport_pose (m r) rows).mp h
  have eq : EqOn f (f ∘ g) (Realizes rows) :=
    fun r h => inv r _ h (sub h) (m r)
  have eq' := eq.of_subset_closure cont (cont.comp gc.continuousOn (sub.closure gc))
    subset_closure (Set.Subset.refl _)
  have value : g p = q := funext e
  exact (eq' hp).trans (congrArg f value)

theorem impossible_on_closure
    (obstruction : ∀ F : ℝ × ℝ → ℂ, ContinuousOn F (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) →
      (∀ x y : ℝ, max |x| |y| = 1 → F (x,y) = F (x,-y)) →
      ¬ Set.InjOn F (Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1))
    (f : Map4 → ℂ) (cont : ContinuousOn f (closure (Realizes rows)))
    (inv : ∀ p q, Realizes rows p → Realizes rows q → Proper p q → f p = f q) :
    ¬ ∀ p q, Realizes rows p → Realizes rows q → f p = f q → Proper p q :=
  impossible_on_image obstruction f (cont.mono squarePose_closure) (fun p q h _ =>
    invariant_on_closure f cont inv p q (squarePose_closure h))

theorem impossible_of_square
    (obstruction : ∀ F : ℝ × ℝ → ℂ, ContinuousOn F (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) →
      (∀ x y : ℝ, max |x| |y| = 1 → F (x,y) = F (x,-y)) →
      ¬ Set.InjOn F (Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1))
    (f : Map4 → ℂ) (cont : Continuous f) (inv : ∀ p q, Proper p q → f p = f q) :
    ¬ ∀ p q, Realizes rows p → Realizes rows q → f p = f q → Proper p q :=
  impossible_on_image obstruction f cont.continuousOn (fun p q _ _ => inv p q)

assert_kernel_only squarePose_continuous
assert_kernel_only squarePose_spec
assert_kernel_only squarePose_injective
assert_kernel_only squarePose_boundary
assert_kernel_only impossible_on_image
assert_kernel_only squarePose_closure
assert_kernel_only invariant_on_closure
assert_kernel_only impossible_on_closure
assert_kernel_only impossible_of_square
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
