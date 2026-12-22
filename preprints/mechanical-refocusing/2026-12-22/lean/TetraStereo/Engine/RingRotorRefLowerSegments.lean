import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefLowerMotion

/-!
# The exact closed cloud of independent isolated oscillators

The displacement along each axis is an affine function of the initial
velocity on that axis. Keeping the full ticket closed during the argument
accounts for simultaneous changes to the starting position and budget.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus.Isolation

open Set Census
open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}
  {E : OrthonormalBasis (Fin n) ℝ X} {k t : Fin n → ℝ} {q v : ℝ → X}
  {x y : X} {B : ℝ}

def offset (E : OrthonormalBasis (Fin n) ℝ X) (k t : Fin n → ℝ) (i : Fin n)
    (x : X) (u : ℝ) : ℝ :=
  Spring.position (k i) ⟪E i,x⟫_ℝ u (t i) - ⟪E i,x⟫_ℝ

def kick (E : OrthonormalBasis (Fin n) ℝ X) (k t : Fin n → ℝ) (i : Fin n)
    (x y : X) : ℝ :=
  (⟪E i,y⟫_ℝ - ⟪E i,x⟫_ℝ * Real.cos (k i * t i)) * k i / Real.sin (k i * t i)

theorem Isolates.offset_injective (r : Isolates k t)
    (E : OrthonormalBasis (Fin n) ℝ X) (i : Fin n) (x : X) :
    Function.Injective (offset E k t i x) := by
  intro u w he
  unfold offset Spring.position at he
  exact (div_left_inj' (r.frequency i).ne').mp (mul_right_cancel₀ (r.active i)
    (add_left_cancel (sub_left_inj.mp he)))

theorem Isolates.displacement (r : Isolates k t) (m : Motion (force E k) q v) (i : Fin n) :
    q (t i) - q 0 = offset E k t i (q 0) ⟪E i,v 0⟫_ℝ • E i := by
  rw [← E.sum_repr' (q (t i) - q 0),Finset.sum_eq_single i]
  · rw [inner_sub_right,coordinate m i (r.frequency i).ne',offset]
  · intro j _ hji
    rw [r.fixed m hji.symm,zero_smul]
  · simp

theorem Isolates.velocity (r : Isolates k t) (m : Motion (force E k) q v) (i : Fin n) :
    kick E k t i (q 0) (q (t i)) = ⟪E i,v 0⟫_ℝ := by
  have hp := (r.frequency i).ne'
  have hs := r.active i
  rw [kick,coordinate m i hp,Spring.position,add_sub_cancel_left]
  field_simp

/-- A closed test on the entire ticket, including its initial point. -/
def segment (E : OrthonormalBasis (Fin n) ℝ X) (k t : Fin n → ℝ) (i : Fin n) :
    Set (Ticket X) :=
  {z | (kick E k t i z.1 z.2.1)^2 / 2 ≤ z.2.2} ∩
  {z | z.2.1 - z.1 = offset E k t i z.1 (kick E k t i z.1 z.2.1) • E i}

theorem closed_segment (E : OrthonormalBasis (Fin n) ℝ X) (k t : Fin n → ℝ) (i : Fin n) :
    IsClosed (segment E k t i) := by
  unfold segment offset kick Spring.position
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

theorem Isolates.segments (r : Isolates k t) (E : OrthonormalBasis (Fin n) ℝ X) :
    observation (force E k) (range t) ⊆ ⋃ i, segment E k t i := by
  apply closure_minimal _ (isClosed_iUnion_of_finite (closed_segment E k t))
  rintro ⟨x,y,b⟩ ⟨_,⟨q,v,s,m,⟨i,rfl⟩,rfl,rfl,rfl⟩,hb⟩
  apply mem_iUnion.mpr
  refine ⟨i,?_,?_⟩
  · change (kick E k t i (q 0) (q (t i)))^2 / 2 ≤ b
    rw [r.velocity m i]
    have h : |⟪E i,v 0⟫_ℝ| ≤ ‖v 0‖ := by
      simpa only [E.norm_eq_one,one_mul] using abs_real_inner_le_norm (E i) (v 0)
    exact le_trans (div_le_div_of_nonneg_right (sq_le_sq.mpr
      (h.trans (le_abs_self _))) (by norm_num)) hb.le
  · change q (t i) - q 0 = offset E k t i (q 0) (kick E k t i (q 0) (q (t i))) • E i
    rw [r.velocity m i,r.displacement m i]

/-- At the boundary of the kinetic budget we take closure only in the budget coordinate. -/
theorem budget_edge {F : X → X} {L : Set ℝ} {h : ℝ} {p : X} (hc : Complete F)
    (hl : h ∈ closure L) (hp : kinetic p ≤ B) :
    (hc.atTime h (x,p)).1 ∈ cloud F L x B := by
  let f := fun C : ℝ => (x,(hc.atTime h (x,p)).1,C)
  have hs : closure (Ioi (kinetic p)) ⊆ f ⁻¹' observation F L :=
    closure_minimal (fun _ hc' => cloud.contains hc hl hc')
      (isClosed_closure.preimage (by unfold f; fun_prop))
  rw [closure_Ioi] at hs
  exact hs hp

/-- For every starting point and budget the cloud is a finite union
of segments parallel to the individual axes. At x = 0 each is centred. -/
theorem Isolates.cloud_iff [FiniteDimensional ℝ X] (r : Isolates k t) :
    y ∈ cloud (force E k) (range t) x B ↔
      ∃ i u, u^2 / 2 ≤ B ∧ y - x = offset E k t i x u • E i := by
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((r.segments E) (show (x,y,B) ∈ observation (force E k) (range t) from hy))
    exact ⟨i,kick E k t i x y,hi.1,hi.2⟩
  · rintro ⟨i,u,hu,he⟩
    let hc := (harmonic_split E k).complete
    have hp : kinetic (u • E i) ≤ B := by
      simpa [kinetic,norm_smul,Real.norm_eq_abs] using hu
    have hs := r.displacement (hc.run (x,u • E i)) i
    rw [hc.start] at hs
    change (hc.atTime (t i) (x,u • E i)).1 - x = offset E k t i x ⟪E i,u • E i⟫_ℝ • E i at hs
    rw [real_inner_smul_right,E.inner_eq_one,mul_one] at hs
    rw [sub_left_inj.mp (he.trans hs.symm)]
    exact budget_edge hc (subset_closure (mem_range_self i)) hp

assert_kernel_only Isolates.offset_injective
assert_kernel_only Isolates.displacement
assert_kernel_only Isolates.velocity
assert_kernel_only closed_segment
assert_kernel_only Isolates.segments
assert_kernel_only budget_edge
assert_kernel_only Isolates.cloud_iff

end TetraStereo.Engine.RingSaddle.Passage.Refocus.Isolation
end
