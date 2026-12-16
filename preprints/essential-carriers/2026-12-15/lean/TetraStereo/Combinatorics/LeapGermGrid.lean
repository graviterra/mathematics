import TetraStereo.KernelOnly
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! # The rational grid and a common rational tilt

The intermediate value argument avoids dividing by the tilt at zero.
Its middle target has strict room on either side, so density supplies a
rational choice satisfying both inequalities.
-/
namespace TetraStereo.Combinatorics.Universal.LeapGerm
noncomputable section

def delta (n : ℕ) : ℝ := 1/(5*((n:ℝ)-1))
def param {n : ℕ} (i : Fin n) : ℝ := -(i.val:ℝ) * delta n
def arc := Set.Icc (-(1:ℝ)/5) 0
def radius (v : ℝ) := Real.sqrt (1+104*v^2)
def Window (n : ℕ) (v : ℝ) : Prop :=
  0 < v ∧ v < 1/100 ∧
  104*v*(1-delta n^2) < 11-10*radius v ∧
  11-10*radius v < 104*v*(1-delta n^2/2)

variable {n : ℕ}

theorem spacing (hn : 3 ≤ n) : 0 < delta n ∧ delta n ≤ 1/10 ∧
    ((n:ℝ)-1)*delta n = 1/5 := by
  have a : (3:ℝ) ≤ n := by exact_mod_cast hn
  have b : 0 < (n:ℝ)-1 := by linarith
  have c : 0 < 5*((n:ℝ)-1) := by positivity
  unfold delta
  refine ⟨by positivity,(div_le_iff₀ c).mpr (by linarith),?_⟩
  field_simp

theorem rational_tilt (hn : 3 ≤ n) : ∃ v : ℚ, Window n v := by
  obtain ⟨hd,hb,_⟩ := spacing hn
  let k : ℝ := 1-3*delta n^2/4
  let f (x : ℝ) := 11 - 10*radius x - 104*x*k
  have cf : Continuous f := by unfold f radius; fun_prop
  have h₀ : 0 < f 0 := by norm_num [f,radius]
  have h₁ : f (1/100) < 0 := by
    have r : 1 ≤ radius (1/100) := Real.one_le_sqrt.mpr (by norm_num)
    unfold f k
    nlinarith
  obtain ⟨x,⟨hx,hy⟩,he⟩ := intermediate_value_Icc'
    (show (0:ℝ) ≤ 1/100 by norm_num) cf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (1/100)) (f 0) from ⟨h₁.le,h₀.le⟩)
  have xp : 0 < x := hx.lt_of_ne (by rintro rfl; linarith)
  have xt : x < 1/100 := hy.lt_of_ne (by rintro rfl; linarith)
  have ok : Window n x := by
    have b : 0 < x*delta n^2 := by positivity
    unfold f k at he
    exact ⟨xp,xt,by linarith,by linarith⟩
  have op : IsOpen {v : ℝ | Window n v} := by
    unfold Window radius
    simp only [Set.setOf_and]
    exact (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_id continuous_const).inter
        ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))))
  obtain ⟨ε,hε,inc⟩ := Metric.isOpen_iff.mp op x ok
  obtain ⟨v,hv⟩ := exists_rat_near x hε
  exact ⟨v,inc (show (v:ℝ) ∈ Metric.ball x ε from by
    rw [Metric.mem_ball,dist_comm,Real.dist_eq]; exact hv)⟩

theorem param_mem (hn : 3 ≤ n) (i : Fin n) : param i ∈ arc := by
  obtain ⟨hd,_,h⟩ := spacing hn
  have b : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have c : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  unfold param
  exact ⟨by nlinarith,by nlinarith⟩

theorem nearest (hn : 3 ≤ n) {p : ℝ} (hp : p ∈ arc) :
    ∃ i : Fin n, |param i - p| ≤ delta n/2 := by
  obtain ⟨hd,_,h⟩ := spacing hn
  obtain ⟨h₁,h₂⟩ := hp
  let t := -p/delta n + 1/2
  have e : t*delta n = -p + delta n/2 := by
    unfold t
    rw [add_mul,div_mul_cancel₀ _ hd.ne']
    ring
  have nt : 0 ≤ t := by
    have := div_nonneg (neg_nonneg.mpr h₂) hd.le
    unfold t
    linarith
  have lt : t < n := (mul_lt_mul_iff_left₀ hd).mp (by linarith)
  let i : Fin n := ⟨⌊t⌋₊,(Nat.floor_lt nt).mpr lt⟩
  have a : (i.val:ℝ)*delta n ≤ t*delta n := mul_le_mul_of_nonneg_right (Nat.floor_le nt) hd.le
  have b : t*delta n < ((i.val:ℝ)+1)*delta n :=
    mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) hd
  exact ⟨i,by unfold param; rw [abs_le]; constructor <;> linarith⟩

theorem separated (hn : 3 ≤ n) {i j : Fin n} (ne : i ≠ j) :
    delta n ≤ |param i - param j| := by
  have h := (spacing hn).1
  have key {a b : Fin n} (e : a < b) : delta n ≤ param a - param b := by
    have t : (a.val:ℝ)+1 ≤ (b.val:ℝ) := by exact_mod_cast e
    unfold param
    nlinarith
  rcases lt_or_gt_of_ne ne with e|e
  · exact (key e).trans (le_abs_self _)
  rw [abs_sub_comm]
  exact (key e).trans (le_abs_self _)

theorem inward (hn : 3 ≤ n) (i : Fin n) :
    ∃ p : ℝ, -1/5 < p ∧ p < 0 ∧
      ∀ j : Fin n, j ≠ i → 15*delta n/16 ≤ |param j - p| := by
  obtain ⟨hd,hb,_⟩ := spacing hn
  obtain ⟨l,u⟩ := param_mem hn i
  have ex : ∃ p : ℝ, -1/5 < p ∧ p < 0 ∧ |param i - p| ≤ delta n / 16 := by
    by_cases e : param i ≤ -1/10
    · exact ⟨param i + delta n/16,by linarith,by linarith,
        by rw [abs_le]; constructor <;> linarith⟩
    exact ⟨param i - delta n/16,by linarith,by linarith,
      by rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨p,a,b,e⟩ := ex
  refine ⟨p,a,b,fun j ne => ?_⟩
  rw [abs_sub_comm]
  linarith [separated hn (Ne.symm ne),abs_sub_le (param i) p (param j)]

assert_kernel_only rational_tilt
assert_kernel_only nearest
assert_kernel_only inward
end
end TetraStereo.Combinatorics.Universal.LeapGerm
