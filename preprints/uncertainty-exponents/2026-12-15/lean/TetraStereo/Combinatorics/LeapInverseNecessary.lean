import TetraStereo.Combinatorics.LeapInverseExact

/-!
# A necessary saturation identity for every Lipschitz observation model

The model here may be an arbitrary subset of a metric space. The input
is a two-sided order estimate for each budget direction. Neither the
existence of orders nor a piecewise linear description is assumed in
the individual comparison lemmas.
-/
namespace TetraStereo.Combinatorics.Inverse
open Filter Topology Set
noncomputable section

variable {I X Y : Type} [MetricSpace X] [MetricSpace Y]

def Fits (F : I → X → Y) (r : I → ℝ) (t : ℝ) (x y : X) :=
  ∀ i, dist (F i x) (F i y) ≤ t ^ r i

/-- A usual two-sided power law for the worst pair distance.
The two sides share the budget exactly. -/
def SharpAt (K : Set X) (F : I → X → Y) (r : I → ℝ) (a : ℝ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (∀ x ∈ K, ∀ y ∈ K, Fits F r t x y → dist x y ≤ C * t ^ a) ∧
    ∃ x ∈ K, ∃ y ∈ K, Fits F r t x y ∧ c * t ^ a ≤ dist x y

def BoundedBlocks (K : Set X) (F : I → X → Y) :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ i, dist (F i x) (F i y) ≤ L * dist x y

def Saturated (α : (I → ℝ) → ℝ) :=
  ∀ r : I → ℝ, (∀ i, 0 < r i) → α (fun i => max (r i) (α r)) = α r

private theorem faster {a b c : ℝ} (h : b < a) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), C * t ^ a < c * t ^ b := by
  have pos := sub_pos.mpr h
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), C * t ^ (a-b) < c := by
    apply (continuous_const.mul (Real.continuous_rpow_const pos.le)).continuousAt.eventually_lt
      continuousAt_const
    simpa [Real.zero_rpow pos.ne'] using hc
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht tp
  have ht' : 0 < (t:ℝ) := tp
  have E : t ^ a = t ^ (a-b) * t ^ b := by rw [← Real.rpow_add ht',sub_add_cancel]
  rw [E,← mul_assoc]
  exact mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos ht' _)

private theorem power_limit {θ : ℝ} (h : 0 < θ) :
    Tendsto (fun t : ℝ => t ^ θ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have e := (Real.continuous_rpow_const h.le).continuousAt (x := (0:ℝ))
    rw [ContinuousAt,Real.zero_rpow h.ne'] at e
    exact e.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.rpow_pos_of_pos ht _

namespace SharpAt
variable {K : Set X} {F : I → X → Y} {r s : I → ℝ} {a b : ℝ}

theorem mono (ha : SharpAt K F r a) (hb : SharpAt K F s b) (le : ∀ i, r i ≤ s i) :
    a ≤ b := by
  obtain ⟨_,C,_,_,h⟩ := ha
  obtain ⟨c,_,hc,_,k⟩ := hb
  by_contra! lt
  obtain ⟨t,⟨u,_⟩,⟨_,x,hx,y,hy,hfit,hd⟩,hf,ht⟩ :=
    (h.and (k.and ((faster lt hc C).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))))).exists
  exact hf.not_ge (hd.trans (u x hx y hy fun i => (hfit i).trans
    (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (le i))))

theorem unique (ha : SharpAt K F r a) (hb : SharpAt K F r b) : a = b :=
  le_antisymm (ha.mono hb fun _ => le_rfl) (hb.mono ha fun _ => le_rfl)

/-- The strongest usable budget for a signal of size t^a is obtained by
raising every loose exponent to a. A time change absorbs all constants. -/
theorem clip (ha : SharpAt K F r a) (hb : SharpAt K F (fun i => max (r i) a) b)
    (hl : BoundedBlocks K F) (hp : 0 < a) : b = a := by
  refine le_antisymm ?_ (ha.mono hb fun _ => le_max_left _ _)
  obtain ⟨L,hL,hF⟩ := hl
  obtain ⟨c,C,hc,_,h⟩ := ha
  obtain ⟨_,D,_,_,k⟩ := hb
  by_contra! lt
  have ob := hp.trans lt
  obtain ⟨θ,hθ,hθ'⟩ := exists_between ((div_lt_one ob).mpr lt)
  have pt := (div_pos hp ob).trans hθ
  have f := faster ((div_lt_iff₀ ob).mp hθ) hc D
  have g := faster (mul_lt_of_lt_one_left hp hθ') zero_lt_one (L*C)
  obtain ⟨t,⟨u,x,hx,y,hy,m,hd⟩,⟨v,_⟩,hf,hg,ht⟩ :=
    (h.and (((power_limit pt).eventually k).and
      (f.and (g.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ)))))).exists
  have fit : Fits F (fun i => max (r i) a) (t ^ θ) x y := by
    intro i
    change dist (F i x) (F i y) ≤ (t ^ θ) ^ max (r i) a
    rw [← Real.rpow_mul ht.1.le]
    rcases le_total (r i) a with h' | h'
    · rw [max_eq_right h']
      refine (hF x hx y hy i).trans ((mul_le_mul_of_nonneg_left (u x hx y hy m) hL).trans ?_)
      rw [← mul_assoc]
      rw [one_mul] at hg
      exact hg.le
    · rw [max_eq_left h']
      exact (m i).trans (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
        (mul_le_of_le_one_left (hp.le.trans h') hθ'.le))
  have high := v x hx y hy fit
  rw [← Real.rpow_mul ht.1.le] at high
  exact hf.not_ge (hd.trans high)

end SharpAt

theorem necessary {K : Set X} {F : I → X → Y} {α : (I → ℝ) → ℝ}
    (hl : BoundedBlocks K F)
    (hp : ∀ r : I → ℝ, (∀ i, 0 < r i) → 0 < α r)
    (h : ∀ r : I → ℝ, (∀ i, 0 < r i) → SharpAt K F r (α r)) :
    Saturated α :=
  fun r hr => (h r hr).clip (h _ fun i => (hr i).trans_le (le_max_left _ _)) hl (hp r hr)

namespace Law
variable (p : Law I) [Fintype I]

theorem blocks_bounded : BoundedBlocks p.space (fun i x => p.block i x) := by
  refine ⟨p.scale,p.scale_nonneg,?_⟩
  intro x _ y _ i
  change dist (p.scale • x.1,x.2.2 i) (p.scale • y.1,y.2.2 i) ≤ _
  rw [Prod.dist_eq,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg p.scale_nonneg]
  have e : dist x y = max (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2)) := by
    rw [Prod.dist_eq,Prod.dist_eq]
  refine max_le (mul_le_mul_of_nonneg_left (by rw [e]; exact le_max_left _ _) p.scale_nonneg) ?_
  refine (dist_le_pi_dist x.2.2 y.2.2 i).trans (le_trans ?_
    (le_mul_of_one_le_left dist_nonneg p.scale_ge))
  rw [e]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem sharp {r : I → ℝ} (hr : ∀ i, 0 < r i) :
    SharpAt p.space (fun i x => p.block i x) r (p.rate r) := by
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hg := p.exact_powers (fun i => (hr i).le) (t := t) ⟨ht.1,ht.2.le⟩
  rw [one_mul]
  obtain ⟨⟨x,hx,y,hy,k,v⟩,u⟩ := hg
  exact ⟨fun a ha b hb h => u ⟨a,ha,b,hb,h,rfl⟩,x,hx,y,hy,k,v.ge⟩

end Law
assert_kernel_only SharpAt.mono
assert_kernel_only SharpAt.unique
assert_kernel_only SharpAt.clip
assert_kernel_only necessary
assert_kernel_only Law.blocks_bounded
assert_kernel_only Law.sharp
end
end TetraStereo.Combinatorics.Inverse
