import TetraStereo.Engine.RingRotorRefMulti
import TetraStereo.Engine.RingRotorRefSharpNodes
import TetraStereo.Engine.RingRotorRefExchangeSix
import TetraStereo.Engine.RingRotorRefPairSurvey

/-!
# Realization of positive mixtures on a four-cycle

Every atom has strictly positive rest parameter smaller than its radius.
The linearization is independent of the mixture because the masses sum to one.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Filter Asymptotics
open scoped Topology
open Real Refocus MassCycle MassCycle.Square
open scoped InnerProductSpace

namespace Sharp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x y p : Positions 4 Y} {i : ZMod 4} {u : ℝ}
    {r : ℕ}

abbrev RingData := ZMod 4 → Profile

def nodes (q : RingData) (i : ZMod 4) := (q i).nodes

def radius (u : ℝ) := if 0 < u then Real.sqrt (u⁻¹) else 1

theorem radius_pos (u : ℝ) : 0 < radius u := by
  unfold radius
  split <;> positivity

def amount (p : Profile) (u : ℝ) := if u ∈ p.nodes then p.mass u else 1

theorem amount_pos (p : Profile) (u : ℝ) : 0 < amount p u := by
  unfold amount
  split
  · exact p.positive _ ‹_›
  · exact one_pos

def stiff (p : Profile) (i : ZMod 4) (u : ℝ) :=
  amount p u * (Exchange.w i + radius u ^ 2)

theorem stiff_pos (p : Profile) (i : ZMod 4) (u : ℝ) : 0 < stiff p i u :=
  mul_pos (amount_pos _ _) (add_pos_of_pos_of_nonneg (bonds pythagorean i).hk (sq_nonneg _))

def atom (q : RingData) (i : ZMod 4) (u : ℝ) : Bond (Positions 4 Y) Y where
  J := Exchange.J Y i
  a := radius u
  k := stiff (q i) i u
  rest := amount (q i) u * radius u ^ 3 / stiff (q i) i u
  hk := stiff_pos _ _ _
  hr := div_pos (mul_pos (amount_pos _ _) (pow_pos (radius_pos _) _)) (stiff_pos _ _ _)
  ha := radius_pos _

variable (q : RingData)

omit [FiniteDimensional ℝ Y] in
theorem valid : Multi.Valid (Exchange.J Y) (nodes q) (atom q) := by
  intro i u hu
  refine ⟨rfl,?_⟩
  have hp := (q i).pos u hu
  change ((radius u)^2)⁻¹ = _
  rw [radius,if_pos hp,Real.sq_sqrt (by positivity),inv_inv]

omit [FiniteDimensional ℝ Y] in
theorem shorter (i : ZMod 4) (u : ℝ) :
    (atom (Y := Y) q i u).rest < (atom (Y := Y) q i u).a := by
  change amount (q i) u * radius u ^ 3 / stiff (q i) i u < radius u
  have hw : 0 < Exchange.w i := (bonds pythagorean i).hk
  rw [div_lt_iff₀ (stiff_pos _ _ _),stiff]
  nlinarith only [mul_pos (radius_pos u) (mul_pos (amount_pos (q i) u) hw)]

omit [FiniteDimensional ℝ Y] in
theorem amplitude (i : ZMod 4) (u : ℝ) :
    (atom (Y := Y) q i u).k * (atom (Y := Y) q i u).rest =
      amount (q i) u * radius u ^ 3 :=
  mul_div_cancel₀ _ (stiff_pos _ _ _).ne'

omit [FiniteDimensional ℝ Y] in
theorem moment (i : ZMod 4) (j : ℕ) :
    Multi.mom (nodes q) (atom (Y := Y) q) i j = (q i).mom j := by
  unfold Multi.mom Profile.mom ScaleMoments.moment
  apply Finset.sum_congr rfl
  intro u hu
  simp only [Multi.weight]
  rw [amplitude]
  change amount (q i) u * radius u ^ 3 / radius u ^ 3 * _ = _
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (radius_pos u).ne'), amount, if_pos (show u ∈ (q i).nodes from hu)]

theorem linear_part {i : ZMod 4} {u : ℝ} (hu : u ∈ nodes q i) :
    (atom (Y := Y) q i u).near =
      (q i).mass u • ((-Exchange.w i) • ((Exchange.J Y i).adjoint.comp (Exchange.J Y i))) := by
  rw [Bond.near,Bond.linear,amplitude]
  change (-(stiff (q i) i u)) • ((Exchange.J Y i).adjoint.comp (Exchange.J Y i)) +
    (amount (q i) u * radius u^3 / radius u) •
      ((Exchange.J Y i).adjoint.comp (Exchange.J Y i)) = _
  rw [← add_smul,smul_smul]
  congr 1
  have hp := radius_pos u
  rw [stiff,amount,if_pos (show u ∈ (q i).nodes from hu)]
  field_simp
  ring

theorem near_eq :
    Multi.near (nodes q) (atom (Y := Y) q) 0 = linearBonds (Exchange.J Y) Exchange.w := by
  simp only [Multi.near,nearMatrix,zero_add,Finset.sum_sigma,linearBonds]
  apply Finset.sum_congr rfl
  intro i _
  have h := (q i).total
  calc
    _ = ∑ u ∈ nodes q i, (q i).mass u •
        ((-Exchange.w i) • ((Exchange.J Y i).adjoint.comp (Exchange.J Y i))) :=
      Finset.sum_congr rfl fun _ hu => linear_part q hu
    _ = _ := by rw [← Finset.sum_smul,nodes,h,one_smul]

def force : Positions 4 Y → Positions 4 Y := Multi.field (nodes q) (atom q) 0

theorem spec : Complete (force (Y := Y) q) :=
  (mixed_split (Finset.univ.sigma (nodes q)) (fun p => atom (Y := Y) q p.1 p.2)
    0 (by intro x y; simp)).complete

theorem analytic : AnalyticOnNhd ℝ (force (Y := Y) q) univ :=
  mixed_analytic _ _ _

theorem regular : ContDiff ℝ 1 (force (Y := Y) q) :=
  (analytic q).contDiff

theorem stationary : force (Y := Y) q 0 = 0 := zero_mixed

theorem third_order :
    (fun x => force (Y := Y) q x - linearBonds (Exchange.J Y) Exchange.w x)
      =O[𝓝 0] fun x => ‖x‖^3 := by
  rw [← near_eq q]
  exact mixed_sub_isBigO_three _ _ _

assert_kernel_only valid
assert_kernel_only shorter
assert_kernel_only moment
assert_kernel_only near_eq
assert_kernel_only spec
assert_kernel_only analytic
assert_kernel_only regular
assert_kernel_only stationary
assert_kernel_only third_order
end Sharp
end TetraStereo.Engine.RingSaddle.Passage
end
