import TetraStereo.Combinatorics.LeapInverseClip

/-!
# Two compact sheets with linear observations

The full signal is a point in the product with its ordinary sup metric.
The first component of each observation is the same scaled base parameter.
The remaining component of block i sees only the i-th clipped reading.
All tests between two signals use differences of these linear observations.
-/
namespace TetraStereo.Combinatorics.Inverse
open Set
noncomputable section

abbrev Signal (I : Type) := (I → ℝ) × ℝ × (I → ℝ)
abbrev Block (I : Type) := (I → ℝ) × ℝ

variable {I : Type}

def flat (z : I → ℝ) : Signal I := (z,0,0)

namespace Law
variable (p : Law I)

def graph (z : I → ℝ) : Signal I := (z,p.form.val z,p.g z)

def space : Set (Signal I) := flat '' {z | Cube z} ∪ p.graph '' {z | Cube z}

theorem flat_mem {z : I → ℝ} (hz : Cube z) : flat z ∈ p.space :=
  Or.inl ⟨z,hz,rfl⟩

theorem graph_mem {z : I → ℝ} (hz : Cube z) : p.graph z ∈ p.space :=
  Or.inr ⟨z,hz,rfl⟩

theorem flat_continuous : Continuous (flat (I := I)) :=
  continuous_id.prodMk continuous_const

theorem graph_continuous : Continuous p.graph :=
  continuous_id.prodMk (p.form.continuous_val.prodMk p.g_continuous)

theorem compact : IsCompact p.space := by
  have h : IsCompact {z : I → ℝ | Cube z} :=
    isCompact_pi_infinite (s := fun _ : I => Icc (0:ℝ) 1) fun _ => isCompact_Icc
  exact (h.image flat_continuous).union (h.image p.graph_continuous)

theorem graph_zero : p.graph 0 = flat 0 := by
  rw [graph,Form.val_zero,p.g_zero]
  rfl

/-- A single integral multiplier suffices for both sheets. -/
def scale : ℝ := max 1 (max (p.form.leaves:ℝ) (p.d:ℝ))

theorem scale_ge : 1 ≤ p.scale := le_max_left _ _
theorem scale_nonneg : 0 ≤ p.scale := zero_le_one.trans p.scale_ge

def block (i : I) : Signal I →ₗ[ℝ] Block I where
  toFun x := (p.scale • x.1,x.2.2 i)
  map_add' x y := by simp [smul_add]
  map_smul' c x := by simp [smul_comm p.scale c]

variable [Fintype I]

def Compatible (e : I → ℝ) (x y : Signal I) :=
  ∀ i, dist (p.block i x) (p.block i y) ≤ e i

theorem compatible_iff {x y : Signal I} {e : I → ℝ} :
    p.Compatible e x y ↔
    (∀ i, p.scale * dist x.1 y.1 ≤ e i) ∧ (∀ i, |x.2.2 i-y.2.2 i| ≤ e i) := by
  unfold Compatible
  have hg (i : I) : dist (p.block i x) (p.block i y) =
      max (p.scale * dist x.1 y.1) |x.2.2 i-y.2.2 i| := by
    change dist (p.scale • x.1,x.2.2 i) (p.scale • y.1,y.2.2 i) = _
    rw [Prod.dist_eq,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg p.scale_nonneg,Real.dist_eq]
  simp only [hg,max_le_iff,forall_and]

theorem swap {x y : Signal I} {e : I → ℝ} (h : p.Compatible e x y) :
    p.Compatible e y x := fun i => (dist_comm _ _).le.trans (h i)

theorem base_gap (z w : I → ℝ) : dist z w ≤ p.scale * dist z w :=
  le_mul_of_one_le_left dist_nonneg p.scale_ge

theorem flat_gap (z w : I → ℝ) : dist (flat z) (flat w) ≤ p.scale * dist z w := by
  simpa [flat,Prod.dist_eq, max_eq_left (dist_nonneg (x := z) (y := w))]
    using p.base_gap z w

theorem graph_gap {z w : I → ℝ} (hz : Cube z) (hw : Cube w) :
    dist (p.graph z) (p.graph w) ≤ p.scale * dist z w := by
  have hval : |p.form.val z - p.form.val w| ≤ p.scale * dist z w :=
    (p.form.gap hz hw).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
  have hg : dist (p.g z) (p.g w) ≤ p.scale * dist z w := by
    apply (dist_pi_le_iff (mul_nonneg p.scale_nonneg dist_nonneg)).mpr
    intro i
    rw [Real.dist_eq,g,g]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le hval ?_)
    refine (Form.power_gap p.d (hz i) (hw i)).trans (mul_le_mul ?_ ?_ (abs_nonneg _)
      p.scale_nonneg)
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · rw [← Real.dist_eq]
      exact dist_le_pi_dist _ _ _
  rw [graph,graph,Prod.dist_eq,Prod.dist_eq,Real.dist_eq]
  exact max_le (p.base_gap z w) (max_le hval hg)

theorem across {z : I → ℝ} (hz : Cube z) (w : I → ℝ) :
    dist (p.graph z) (flat w) = max (dist z w) (p.form.val z) := by
  have hg : dist (p.g z) 0 ≤ p.form.val z := by
    apply (dist_pi_le_iff (p.form.range hz).1).mpr
    intro i
    rw [Real.dist_eq,Pi.zero_apply,sub_zero,abs_of_nonneg (p.g_bounds hz i).1]
    exact (p.g_bounds hz i).2
  rw [graph,flat,Prod.dist_eq,Prod.dist_eq,Real.dist_eq,sub_zero,
    abs_of_nonneg (p.form.range hz).1,max_eq_left hg]

/-- Candidate extremal distance, including budgets with zero entries. -/
def diameter (e : I → ℝ) := p.form.val (fun i => p.root (e i))

theorem some_small {e : I → ℝ} (he : Cube e) : ∃ i, e i ≤ p.diameter e := by
  by_cases hp : ∀ i, 0 < e i
  · let t : ℝ := 1/2
    have ht : 0 < t := by norm_num [t]
    have ht' : t < 1 := by norm_num [t]
    let r := fun i => Real.log (e i) / Real.log t
    have hr : ∀ i, 0 ≤ r i := fun i =>
      div_nonneg_of_nonpos (Real.log_nonpos (he i).1 (he i).2) (Real.log_neg ht ht').le
    have ee : e = fun i => t ^ r i := by
      funext i
      dsimp [r]
      rw [Real.rpow_def_of_pos ht,mul_div_cancel₀ _ (Real.log_neg ht ht').ne,Real.exp_log (hp i)]
    obtain ⟨i,hi⟩ := p.bound r hr
    refine ⟨i,?_⟩
    rw [ee,diameter,p.value ht ht'.le]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht'.le hi
  · obtain ⟨i,hi⟩ := not_forall.mp hp
    exact ⟨i,(le_of_not_gt hi).trans (p.form.range (p.root_cube he)).1⟩

private theorem across_bound {e z w : I → ℝ} (he : Cube e) (hz : Cube z)
    (h : p.Compatible e (p.graph z) (flat w)) :
    dist (p.graph z) (flat w) ≤ p.diameter e := by
  obtain ⟨i,hi⟩ := p.some_small he
  obtain ⟨b,gap⟩ := p.compatible_iff.mp h
  rw [p.across hz]
  refine max_le ((p.base_gap z w).trans ((b i).trans hi)) (p.cross_bound hz he ?_)
  intro j
  have h' : |p.g z j - 0| ≤ e j := gap j
  rwa [sub_zero,abs_of_nonneg (p.g_bounds hz j).1] at h'

theorem upper {e : I → ℝ} (he : Cube e) {x y : Signal I}
    (hx : x ∈ p.space) (hy : y ∈ p.space) (h : p.Compatible e x y) :
    dist x y ≤ p.diameter e := by
  obtain ⟨i,hi⟩ := p.some_small he
  have hb := ((p.compatible_iff.mp h).1 i).trans hi
  rcases hx with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩ <;> rcases hy with ⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
  · exact (p.flat_gap z w).trans hb
  · rw [dist_comm]
    exact p.across_bound he hw (p.swap h)
  · exact p.across_bound he hz h
  · exact (p.graph_gap hz hw).trans hb

end Law
assert_kernel_only Law.compact
assert_kernel_only Law.compatible_iff
assert_kernel_only Law.graph_gap
assert_kernel_only Law.upper
end
end TetraStereo.Combinatorics.Inverse
