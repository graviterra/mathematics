import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find

/-!
# Graviterra — simultaneously additive integral representatives of real slopes

We want integer exponents of slope r, additive eventually for each pair
of fixed slopes. Ordinary floors need not be additive. First round on
a factorial grid, ensuring that every rational multiple is eventually
integral. Then split the rational-linear map taking a sequence to its
slope. This makes all the additive identities coherent at once.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Grid

open Function Filter
open scoped Topology

def level (n : ℕ) := Nat.findGreatest (fun m => m * m.factorial ≤ n) n
def stride (n : ℕ) := (level n).factorial

lemma fits (n : ℕ) : level n * stride n ≤ n :=
  Nat.findGreatest_spec (P := fun m => m * m.factorial ≤ n) (Nat.zero_le n) (by simp)

lemma diverges : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (m * m.factorial)] with n hn ht
  exact Nat.le_findGreatest hn ht

lemma slow : Tendsto (fun n => (stride n : ℝ) / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 1 / (level n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp diverges)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0,diverges.eventually (eventually_gt_atTop 0)] with n hn hm
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm),one_mul,mul_comm]
  exact_mod_cast fits n

def roundTo (r : ℝ) (n : ℕ) := (⌊r*n / stride n⌋ : ℝ) * stride n

lemma slope (r : ℝ) : Tendsto (fun n => roundTo r n / n) atTop (𝓝 r) := by
  have ht := (tendsto_const_nhds (x := r)).sub slow
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hs : (0:ℝ) < stride n := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [le_div_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne',sub_le_iff_le_add]
    have h := ((div_lt_iff₀ hs).mp (Int.lt_floor_add_one (r*n / stride n))).le
    rwa [add_mul,one_mul] at h
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp (Int.floor_le _)

lemma integral (r : ℝ) (q : ℚ) : ∀ᶠ n in atTop, ∃ z : ℤ, (q:ℝ) * roundTo r n = z := by
  filter_upwards [diverges.eventually (eventually_ge_atTop q.den)] with n hn
  obtain ⟨c,hc⟩ := Nat.dvd_factorial q.den_pos hn
  have he : (stride n:ℝ) = (q.den:ℝ)*c := by exact_mod_cast hc
  let z := ⌊r*n / stride n⌋
  refine ⟨q.num * z * c,?_⟩
  change (q:ℝ) * ((z:ℝ) * stride n) = _
  conv_lhs => rhs; rhs; rw [he]
  have hd : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  rw [Rat.cast_def,Int.cast_mul,Int.cast_mul,Int.cast_natCast]
  calc
    _ = ((q.num:ℝ) / q.den * q.den) * z * c := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hd]

def compatible : Submodule ℚ (ℝ × (ℕ → ℝ)) where
  carrier := {x | Tendsto (fun n => x.2 n / n) atTop (𝓝 x.1) ∧
    ∀ q : ℚ, ∀ᶠ n in atTop, ∃ z : ℤ, (q:ℝ) * x.2 n = z}
  zero_mem' := by
    constructor
    · simp
    intro q
    exact Eventually.of_forall fun _ => ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,k⟩
    constructor
    · simpa only [Prod.snd_add,Pi.add_apply,Prod.fst_add,add_div] using ha.add hb
    intro q
    filter_upwards [h q,k q] with n hn hm
    obtain ⟨z,hz⟩ := hn
    obtain ⟨w,hw⟩ := hm
    exact ⟨z+w,by rw [Prod.snd_add,Pi.add_apply,mul_add,hz,hw,Int.cast_add]⟩
  smul_mem' := by
    rintro c a ⟨ha,h⟩
    constructor
    · simpa only [Prod.smul_snd,Pi.smul_apply,Prod.smul_fst,Rat.smul_def,mul_div_assoc]
        using (tendsto_const_nhds (x := (c:ℝ))).mul ha
    intro q
    filter_upwards [h (q*c)] with n hn
    obtain ⟨z,hz⟩ := hn
    exact ⟨z,by rw [Prod.smul_snd,Pi.smul_apply,Rat.smul_def,← mul_assoc,← Rat.cast_mul,hz]⟩

def projection : compatible →ₗ[ℚ] ℝ :=
  (LinearMap.fst ℚ ℝ (ℕ → ℝ)).comp compatible.subtype

theorem split : ∃ L : ℝ →ₗ[ℚ] compatible, projection.comp L = LinearMap.id := by
  apply projection.exists_rightInverse_of_surjective
  apply LinearMap.range_eq_top.mpr
  exact fun r => ⟨⟨(r,roundTo r),slope r,integral r⟩,rfl⟩

#print axioms slow
#print axioms slope
#print axioms integral
#print axioms split

end Graviterra.Hat.Arithmetic.Grid
