import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRelease
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

/-!
# A ring of particles in mass-weighted coordinates

For physical positions q and positive masses m, put xᵢ = √mᵢ • qᵢ
and cᵢ = 1 / √mᵢ. Then edge i reads qᵢ − qᵢ₊₁. Cutting the
anchor lets a rigid translation of one arc change just two edges.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.MassCycle

open scoped InnerProductSpace

abbrev Positions (n : ℕ) (Y : Type) := PiLp 2 (fun _ : ZMod n => Y)

variable {n : ℕ} [NeZero n] {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {c : ZMod n → ℝ} {a i : ZMod n}

/-- Oriented displacement in physical space. -/
def edge (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (c : ZMod n → ℝ) (i : ZMod n) : Positions n Y →L[ℝ] Y :=
  c i • PiLp.proj 2 (fun _ : ZMod n => Y) i -
    c (i+1) • PiLp.proj 2 (fun _ : ZMod n => Y) (i+1)

theorem edge_apply (c : ZMod n → ℝ) (i : ZMod n) (x : Positions n Y) :
    edge Y c i x = c i • x i - c (i+1) • x (i+1) := rfl

theorem closes (c : ZMod n → ℝ) (x : Positions n Y) : ∑ i, edge Y c i x = 0 := by
  simp only [edge_apply, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
    (fun j => c j • x j)).symm

/-- Translate the vertices a+1 through i by z in physical space. -/
def arc (c : ZMod n → ℝ) (a i : ZMod n) (z : Y) : Positions n Y :=
  WithLp.toLp 2 fun j => (c j)⁻¹ • if (j-a-1).val < (i-a).val then z else 0

theorem release (hc : ∀ j, 0 < c j) (hi : i ≠ a) (z : Y) :
    Release (edge Y c) a i z (arc c a i z) := by
  have hp : 0 < (i-a).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hi)
  have hl := (i-a).val_lt
  haveI : Fact (1 < n) := ⟨by omega⟩
  have hstep (j : ZMod n) (hj : j ≠ a) : (j-a-1).val = (j-a).val - 1 := by
    have h : 0 < (j-a).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hj)
    rw [ZMod.val_sub (by rw [ZMod.val_one]; exact h), ZMod.val_one]
  have hdiff (j : ZMod n) : edge Y c j (arc c a i z) =
      (if (j-a-1).val < (i-a).val then z else 0) -
      (if (j-a).val < (i-a).val then z else 0) := by
    have he : j + 1 - a - 1 = j - a := by abel
    simp only [edge_apply, arc, smul_inv_smul₀ (hc _).ne', he]
  constructor
  · rw [hdiff, sub_self, zero_sub, ZMod.val_neg_of_ne_zero, ZMod.val_one, ZMod.val_zero,
      if_neg (by omega), if_pos hp, zero_sub]
  · rw [hdiff, hstep i hi, if_pos (by omega), if_neg (lt_irrefl _), sub_zero]
  · intro j hji hja
    have hne : (j-a).val ≠ (i-a).val := fun e =>
      hji (sub_left_inj.mp (ZMod.val_injective n e))
    simp only [hdiff, hstep j hja, show (j-a).val - 1 < (i-a).val ↔ (j-a).val < (i-a).val by
      omega, sub_self]

private def site (i : ZMod n) (z : Y) : Positions n Y :=
  WithLp.toLp 2 fun j => if j = i then z else 0

private theorem site_inner (i : ZMod n) (z : Y) (x : Positions n Y) :
    ⟪site i z,x⟫_ℝ = ⟪z,x i⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [site]
  · intro j _ hj
    simp [site, hj]
  · simp

variable [FiniteDimensional ℝ Y]

/-- The two endpoints receive opposite physical forces. -/
theorem adjoint_apply (c : ZMod n → ℝ) (i : ZMod n) (z : Y) (j : ZMod n) :
    ((edge Y c i).adjoint z) j =
      (if j = i then c i • z else 0) - (if j = i+1 then c (i+1) • z else 0) := by
  have h : (edge Y c i).adjoint z = site i (c i • z) - site (i+1) (c (i+1) • z) := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left, edge_apply, inner_sub_right, inner_sub_left,
      site_inner, site_inner, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
  rw [h]
  rfl

/-- The mass-weighted force at each vertex is its scale times the
difference of its outgoing and incoming bond forces. -/
theorem vertex_force (c : ZMod n → ℝ) (f : ZMod n → Y) (j : ZMod n) :
    (∑ i, (edge Y c i).adjoint (f i)) j = c j • (f j - f (j-1)) := by
  have coord (v : ZMod n → Positions n Y) : (∑ i, v i) j = ∑ i, v i j :=
    map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ZMod n => Y) j) v Finset.univ
  have hs (i : ZMod n) : j = i+1 ↔ j-1 = i := sub_eq_iff_eq_add.symm
  simp [coord, adjoint_apply, Finset.sum_sub_distrib, hs, smul_sub]

/-- Every anchor on a simple cycle of at least four vertices meets the
single-loop hypotheses. Only the disjoint-edge step uses the size bound. -/
theorem singleLoop (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hn : 4 ≤ n) (hc : ∀ j, 0 < c j) (a : ZMod n) :
    SingleLoop (edge Y c) a := by
  refine ⟨closes c, fun i hi z => ⟨_, release hc hi z⟩, ?_⟩
  have hcard : ({a, a+1, a-1} : Finset (ZMod n)).card < Finset.univ.card (α := ZMod n) := by
    rw [Finset.card_univ, ZMod.card]
    exact lt_of_le_of_lt Finset.card_le_three hn
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  have hprev : a ≠ i+1 := fun e => hi.2.2 (sub_eq_iff_eq_add.mpr e).symm
  refine ⟨i, hi.1, fun z => ?_⟩
  simp [edge_apply, adjoint_apply, Ne.symm hi.1, Ne.symm hi.2.1, hprev]

/-- Inverse square root of mass at each particle. -/
def scale (m : ZMod n → ℝ) (i : ZMod n) : ℝ := (Real.sqrt (m i))⁻¹

/-- Physical positions or velocities in mass-weighted coordinates. -/
def encode (m : ZMod n → ℝ) (q : ZMod n → Y) : Positions n Y :=
  WithLp.toLp 2 fun i => Real.sqrt (m i) • q i

/-- Return to physical units at each vertex. -/
def decode (m : ZMod n → ℝ) (x : Positions n Y) (j : ZMod n) : Y := scale m j • x j

omit [NeZero n] [FiniteDimensional ℝ Y] in
theorem decode_encode {m : ZMod n → ℝ} (hm : ∀ j, 0 < m j) (q : ZMod n → Y) :
    decode m (encode m q) = q := by
  funext j
  exact inv_smul_smul₀ (Real.sqrt_pos.mpr (hm j)).ne' _

omit [NeZero n] [FiniteDimensional ℝ Y] in
theorem encode_decode {m : ZMod n → ℝ} (hm : ∀ j, 0 < m j) (x : Positions n Y) :
    encode m (decode m x) = x := by
  apply PiLp.ext
  intro j
  exact smul_inv_smul₀ (Real.sqrt_pos.mpr (hm j)).ne' _

omit [FiniteDimensional ℝ Y] in
theorem edge_encode {m : ZMod n → ℝ} (hm : ∀ j, 0 < m j) (q : ZMod n → Y) (i : ZMod n) :
    edge Y (scale m) i (encode m q) = q i - q (i+1) := by
  simp only [edge_apply, scale, encode, inv_smul_smul₀ (Real.sqrt_pos.mpr (hm _)).ne']

omit [FiniteDimensional ℝ Y] in
theorem kinetic {m : ZMod n → ℝ} (hm : ∀ j, 0 < m j) (v : ZMod n → Y) :
    ‖encode m v‖ ^ 2 = ∑ i, m i * ‖v i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖Real.sqrt (m i) • v i‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hm i).le]

/-- Returning from the mass-weighted acceleration to physical coordinates
recovers Newton's force divided by the mass of the vertex. -/
theorem acceleration {m : ZMod n → ℝ} (hm : ∀ j, 0 < m j) (f : ZMod n → Y) (j : ZMod n) :
    scale m j • (∑ i, (edge Y (scale m) i).adjoint (f i)) j =
      (m j)⁻¹ • (f j - f (j-1)) := by
  rw [vertex_force, smul_smul, scale, ← sq, inv_pow, Real.sq_sqrt (hm j).le]

/-- The assembled field in physical coordinates for arbitrary oriented bond laws. -/
theorem assembled_physical {m : ZMod n → ℝ} (hm : ∀ j, 0 < m j)
    (f : ZMod n → Y → Y) (q : ZMod n → Y) (j : ZMod n) :
    decode m (assembled (edge Y (scale m)) f (encode m q)) j =
      (m j)⁻¹ • (f j (q j - q (j+1)) - f (j-1) (q (j-1) - q j)) := by
  unfold decode assembled
  rw [acceleration hm (fun i => f i (edge Y (scale m) i (encode m q))) j]
  simp only [edge_encode hm, sub_add_cancel]

theorem of_mass (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hn : 4 ≤ n) {m : ZMod n → ℝ} (hm : ∀ j, 0 < m j)
    (a : ZMod n) : SingleLoop (edge Y (scale m)) a :=
  singleLoop Y hn (fun j => inv_pos.mpr (Real.sqrt_pos.mpr (hm j))) a

assert_kernel_only edge_apply
assert_kernel_only closes
assert_kernel_only release
assert_kernel_only adjoint_apply
assert_kernel_only vertex_force
assert_kernel_only singleLoop
assert_kernel_only decode_encode
assert_kernel_only encode_decode
assert_kernel_only edge_encode
assert_kernel_only kinetic
assert_kernel_only acceleration
assert_kernel_only assembled_physical
assert_kernel_only of_mass

end TetraStereo.Engine.RingSaddle.Passage.MassCycle
end
