import TetraStereo.HollowProjection
import TetraStereo.HollowBox

/-! From an integral obstruction to a forbidden projection.
The integer rounding step holds on lattice vertices and then extends
to their convex hull. -/
noncomputable section
namespace Hollow.Simplex
open Set Filter Topology
variable {n u N : ℕ}

def drop (n : ℕ) : Vec (n+1) →ₗ[ℝ] Vec n where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem drop_onto (n : ℕ) : drop n '' lattice (n+1) = lattice n := by
  ext y
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨fun i => z i.succ,rfl⟩
  · rintro ⟨z,rfl⟩
    let t : Fin (n+1) → ℤ := Fin.cons 0 z
    refine ⟨_,⟨t,rfl⟩,?_⟩
    ext i
    change (t i.succ : ℝ) = (z i : ℝ)
    simp [t]

def price (w : Fin n → ℤ) : Vec n →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (w i : ℝ) * x i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

def Shadow (u : ℕ) (P : Set (Vec (n+1))) : Prop :=
  LatticePolytope P ∧ ∃ x ∈ P, ∀ i : Fin n, (u : ℝ) < x i.succ

theorem shadow_of_grid {P : Set (Vec (n+1))} (lat : LatticePolytope P)
    (hu : 0 < u) (nn : ∀ x ∈ P, ∀ i, 0 ≤ x i)
    (point : ∃ w ∈ lattice n, (u : ℝ) • w ∈ interior (drop n '' P)) : Shadow u P := by
  obtain ⟨_,⟨z,rfl⟩,inside⟩ := point
  have step : ∀ δ : Vec n, ∃ ε : ℝ, 0 < ε ∧
      ∃ x ∈ P, drop n x = (u : ℝ) • (fun j => (z j : ℝ)) + ε • δ := by
    intro δ
    let g := fun t : ℝ => (u : ℝ) • (fun j => (z j : ℝ)) + t • δ
    have h : Continuous g := by unfold g; fun_prop
    have m : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ drop n '' P := by
      apply h.continuousWithinAt.eventually
      change drop n '' P ∈ 𝓝 (g 0)
      simpa only [g,zero_smul,add_zero] using mem_interior_iff_mem_nhds.mp inside
    exact (Eventually.and self_mem_nhdsWithin m : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ Ioi 0 ∧ g t ∈ drop n '' P).exists
  obtain ⟨ε,he,x,hx,e⟩ := step (fun _ => -1)
  have pos (i : Fin n) : (1 : ℝ) ≤ z i := by
    have eq : x i.succ = (u : ℝ) * z i + ε * (-1) := congrFun e i
    have xp := nn x hx i.succ
    have zi : (0 : ℝ) < z i :=
      pos_of_mul_pos_right (show 0 < (u : ℝ) * z i by linarith) (by positivity)
    exact_mod_cast (show (1 : ℤ) ≤ z i by exact Int.add_one_le_of_lt (by exact_mod_cast zi : (0:ℤ) < z i))
  obtain ⟨t,ht,y,hy,ey⟩ := step (fun _ => 1)
  refine ⟨lat,y,hy,fun i => ?_⟩
  have eq : y i.succ = (u : ℝ) * z i + t * 1 := congrFun ey i
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg u) (pos i)]

theorem MaximalPoly.shadow {P : Set (Vec (n+1))} (maxi : MaximalPoly u P)
    (hu : 0 < u) (nn : ∀ x ∈ P, ∀ i, 0 ≤ x i) : Shadow u P := by
  exact shadow_of_grid maxi.1 hu nn (maxi.projection (drop n) (drop_onto n) (by omega))

theorem no_cut {P : Set (Vec (n+1))} (maxi : Shadow u P)
    (w : Fin n → ℤ) (hw : ∀ i, 0 ≤ w i)
    (budget : ∀ x ∈ P, x ∈ lattice (n+1) →
      price w (drop n x) ≤ (u : ℝ) * ∑ i, (w i : ℝ)) :
    ∀ i, w i = 0 := by
  obtain ⟨y,hy,inc⟩ := maxi.2
  let C := (u : ℝ) * ∑ i, (w i : ℝ)
  have all : P ⊆ {y | price w (drop n y) ≤ C} := by
    have cv := (convex_Iic C).linear_preimage ((price w).comp (drop n))
    obtain ⟨S,_,lat,eq⟩ := maxi.1
    refine eq ▸ convexHull_min ?_ cv
    intro y hy
    exact budget y (eq ▸ subset_convexHull ℝ S hy) (lat hy)
  intro i
  by_contra hi
  have hv : price w (drop n y) ≤ C := all hy
  apply hv.not_gt
  unfold C
  rw [Finset.mul_sum]
  change _ < ∑ j : Fin n, (w j : ℝ) * y j.succ
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · rw [mul_comm (u : ℝ)]
    exact mul_le_mul_of_nonneg_left (inc j).le (by exact_mod_cast hw j)
  rw [mul_comm (u : ℝ)]
  exact mul_lt_mul_of_pos_left (inc i) (by exact_mod_cast lt_of_le_of_ne (hw i) (Ne.symm hi))

end Hollow.Simplex
assert_kernel_only Hollow.Simplex.no_cut

namespace Hollow.Simplex
open Set Finset
variable {n u N : ℕ}

/-- Floor approximations only need a one-sided bound on each coordinate.
The weights need not be sorted in this step. -/
structure InnerWeight (u : ℕ) (L : Vec (n+1)) (a : ℕ → ℕ) (N : ℕ) : Prop where
  grid : 0 < u
  pos : ∀ i, 0 < L i
  denom : 0 < N
  num : ∀ i < n, 0 < a i
  scale : ∀ i : Fin n, (a i : ℝ) * L i.succ ≤ (u : ℝ) * N

variable {L : Vec (n+1)} {a : ℕ → ℕ}

theorem InnerWeight.unique (e : InnerWeight u L a N) {P : Set (Vec (n+1))}
    (maxi : Shadow u P) (sub : P ⊆ region L 1) : Box.Unique u N a n := by
  intro z t ht hz
  let w : Fin n → ℤ := fun i => max (-z i) 0
  have hn (i : Fin n) : 0 ≤ w i := le_max_right _ _
  have lt (i : Fin n) : (w i : ℝ) < (t : ℝ) / L i.succ := by
    have h : (u : ℤ) * N * w i < (a i : ℤ) * t := by
      unfold w
      rcases le_total (-z i) 0 with h|h
      · rw [max_eq_right h,mul_zero]
        exact mul_pos (Int.natCast_pos.mpr (e.num i i.isLt)) ht
      · rw [max_eq_left h,mul_neg]
        linarith only [hz i i.isLt]
    have r : (u : ℝ) * N * w i < (a i : ℝ) * t := by exact_mod_cast h
    have hww : (0 : ℝ) ≤ w i := by exact_mod_cast hn i
    have sr := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (e.scale i) hww) r
    rw [mul_assoc] at sr
    rw [lt_div_iff₀ (e.pos _),mul_comm]
    exact lt_of_mul_lt_mul_left sr (by positivity)
  have sw : t - 1 ≤ (u : ℤ) * ∑ i, w i := by
    have h : -(∑ j ∈ range n, z j) ≤ ∑ i, w i := by
      rw [← sum_neg_distrib, ← Fin.sum_univ_eq_sum_range (fun i => -z i)]
      exact sum_le_sum fun i _ => le_max_left _ _
    unfold t
    linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg u)]
  have budget : ∀ x ∈ P, x ∈ lattice (n+1) →
      price w (drop n x) ≤ (u : ℝ) * ∑ i, (w i : ℝ) := by
    rintro _ hx ⟨v,rfl⟩
    let x : Vec (n+1) := fun i => (v i : ℝ)
    have nn := (sub hx).1
    have hg := (sub hx).2
    have hp : (0 : ℝ) < t := by exact_mod_cast ht
    have hlt : ∑ i : Fin n, (w i : ℝ) * x i.succ < (t : ℝ) := by
      let c := fun i : Fin (n+1) => (t : ℝ) / L i
      have cap : ∑ i, c i * x i ≤ (t : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hg hp.le
        rw [mul_one,gauge,mul_sum] at h
        refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
        change (t : ℝ) / L i * x i = (t : ℝ) * (x i / L i)
        ring
      rw [Fin.sum_univ_succ] at cap
      by_cases ex : ∃ i : Fin n, 0 < x i.succ
      · obtain ⟨i,hi⟩ := ex
        have hs : ∑ j : Fin n, (w j : ℝ) * x j.succ < ∑ j : Fin n, c j.succ * x j.succ :=
          sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (lt j).le (nn _))
            ⟨i,mem_univ _,mul_lt_mul_of_pos_right (lt i) hi⟩
        have h0 : 0 ≤ c 0 * x 0 := mul_nonneg (div_pos hp (e.pos _)).le (nn _)
        linarith only [cap,h0,hs]
      push Not at ex
      exact lt_of_le_of_lt (sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hn j) (ex j)) hp
    have iz : ∑ i : Fin n, w i * v i.succ < t := by unfold x at hlt; exact_mod_cast hlt
    have ib : ∑ i : Fin n, w i * v i.succ ≤ (u : ℤ) * ∑ i, w i := le_trans (by omega) sw
    change ∑ i : Fin n, (w i : ℝ) * (v i.succ : ℝ) ≤ (u : ℝ) * ∑ i, (w i : ℝ)
    exact_mod_cast ib
  have all := no_cut maxi w hn budget
  have zp : ∀ i ∈ range n, 0 ≤ z i := by
    intro i hi
    have h : -z i ≤ 0 := (le_max_left _ _).trans_eq (all ⟨i,mem_range.mp hi⟩)
    omega
  have le : (∑ i ∈ range n, z i) ≤ 0 := by
    by_contra! p
    have h := mul_pos (Int.natCast_pos.mpr e.grid) p
    unfold t at ht
    omega
  intro i hi
  exact le_antisymm ((single_le_sum zp (mem_range.mpr hi)).trans le) (zp _ (mem_range.mpr hi))

end Hollow.Simplex
assert_kernel_only Hollow.Simplex.InnerWeight.unique
#print axioms Hollow.Simplex.InnerWeight.unique
