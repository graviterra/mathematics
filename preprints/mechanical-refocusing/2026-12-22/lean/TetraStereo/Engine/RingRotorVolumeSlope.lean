import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeLinks

/-!
# Small kinetic energy returns test every force direction
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

variable {D : Set X} {B a C : ℝ}

theorem cheap (h : C < ‖x‖) (hp : 0 ≤ C) (hb : 0 < B) :
    ∃ v : X, kinetic v < B ∧ C*‖v‖ < ‖⟪x,v⟫_ℝ‖ := by
  have ht : Continuous (fun r : ℝ => kinetic (r • x)) := by unfold kinetic; fun_prop
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), kinetic (t • x) < B :=
    ht.continuousAt.eventually (gt_mem_nhds (by simpa [kinetic] using hb))
  obtain ⟨t,he,ht'⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r)).exists
  refine ⟨t • x,he,?_⟩
  rw [norm_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos ht',abs_of_nonneg (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h (mul_pos ht' (hp.trans_lt h))]

theorem OnReturns.of_bound (hv : Work G V) (h : ∀ x ∈ D, ‖G x‖ ≤ C)
    (hd : Convex ℝ D) (S : Spectrum X) (B : ℝ) : OnReturns S D B C V := by
  intro _ _ x hx y hy _ _
  refine hd.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hv.diff z) ?_ hx hy
  intro z hz
  rw [(hv z).fderiv,innerSL_apply_norm,norm_neg]
  exact h _ hz


variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A strict violation selects an open phase patch, with as little
kinetic energy as desired. Recurrence tests the derivative there. -/
theorem OnReturns.bound (hr : OnReturns (limit (travel F L)) D B C V)
    (hl : Returns L) (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hu : Work F U) (hb : Confined U) (hg : Continuous G) (hv : Work G V)
    (ho : IsOpen D) (hB : 0 < B) (hp : 0 ≤ C) (hx : x ∈ D) : ‖G x‖ ≤ C := by
  by_contra! hn
  obtain ⟨u,hu',he⟩ := cheap hn hp hB
  let P := {z : X × X | z.1 ∈ D ∧ kinetic z.2 < B ∧ C*‖z.2‖ < ‖⟪G z.1,z.2⟫_ℝ‖}
  have hP : IsOpen P := (ho.preimage continuous_fst).inter
    ((isOpen_lt (show Continuous (fun p : X × X => kinetic p.2) by
      unfold kinetic; fun_prop) continuous_const).inter
      (isOpen_lt (show Continuous (fun z : X × X => C*‖z.2‖) by fun_prop)
        (show Continuous (fun z : X × X => ‖⟪G z.1,z.2⟫_ℝ‖) by fun_prop)))
  have hne : P.Nonempty := ⟨(x,u),hx,hu',he⟩
  obtain ⟨a,ha,z,hz,ha'⟩ := hl.visits hc hf hu hb hP hne
  have h := hr.velocity hu hv ho (hc.run z) ha (by rw [hc.start]; exact hz.1)
    ha'.1 (by rw [hc.start]; exact hz.2.1) ha'.2.1
  exact ha'.2.2.not_ge h

theorem exact_bound (hl : Returns L) (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hu : Work F U) (hb : Confined U) (hg : Continuous G) (hv : Work G V)
    (ho : IsOpen D) (hd : Convex ℝ D) (hB : 0 < B) (hp : 0 ≤ C) :
    OnReturns (limit (travel F L)) D B C V ↔ ∀ x ∈ D, ‖G x‖ ≤ C :=
  ⟨fun hr _ => hr.bound hl hc hf hu hb hg hv ho hB hp,fun h =>
    OnReturns.of_bound hv h hd _ _⟩

assert_kernel_only cheap
assert_kernel_only OnReturns.of_bound
assert_kernel_only OnReturns.bound
assert_kernel_only exact_bound

end TetraStereo.Engine.RingSaddle.Passage
end
