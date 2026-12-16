import TetraStereo.Combinatorics.LeapClockPrefix

/-! # Both asymptotic bounds of the primorial cost ratio -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

namespace SameBounds
variable {ι κ η : Type} [Preorder ι] [Preorder κ] [Preorder η]
  {f : ι → ℝ} {g : κ → ℝ} {k : η → ℝ}

theorem trans (a : SameBounds f g) (b : SameBounds g k) : SameBounds f k :=
  ⟨fun l => (a.1 l).trans (b.1 l),fun l => (a.2 l).trans (b.2 l)⟩

theorem symm (a : SameBounds f g) : SameBounds g f :=
  ⟨fun l => (a.1 l).symm,fun l => (a.2 l).symm⟩

theorem close {u : ι → ℝ} (a : Tendsto (fun i => f i - u i) atTop (𝓝 0)) :
    SameBounds f u := by
  constructor
  · intro l
    constructor <;> intro t z zl
    · obtain ⟨b,zb,bl⟩ := exists_between zl
      filter_upwards [t b bl,a.eventually (gt_mem_nhds (sub_pos.mpr zb))] with i h e
      linarith
    obtain ⟨b,zb,bl⟩ := exists_between zl
    filter_upwards [t b bl,a.eventually (lt_mem_nhds (sub_neg.mpr zb))] with i h e
    linarith
  intro l
  constructor <;> intro t z zl
  · obtain ⟨b,lb,bz⟩ := exists_between zl
    filter_upwards [t b lb,a.eventually (lt_mem_nhds (sub_neg.mpr bz))] with i h e
    linarith
  obtain ⟨b,lb,bz⟩ := exists_between zl
  filter_upwards [t b lb,a.eventually (gt_mem_nhds (sub_pos.mpr bz))] with i h e
  linarith

theorem times {u v : ι → ℝ} (a : Tendsto v atTop (𝓝 1))
    (eq : ∀ᶠ i in atTop, u i = f i * v i) : SameBounds f u := by
  have p := a.eventually (lt_mem_nhds zero_lt_one)
  have h (b : ℝ) : Tendsto (fun i => b * v i) atTop (𝓝 b) := by
    simpa using a.const_mul b
  constructor
  · intro l
    constructor <;> intro t z zl
    · obtain ⟨b,zb,bl⟩ := exists_between zl
      filter_upwards [t b bl,(h b).eventually (lt_mem_nhds zb),eq,p] with i s e d pos
      rw [d]
      exact e.trans (mul_lt_mul_of_pos_right s pos)
    obtain ⟨b,zb,bl⟩ := exists_between zl
    filter_upwards [t b bl,(h z).eventually (gt_mem_nhds zb),eq,p] with i s e d pos
    rw [d] at s
    exact lt_of_mul_lt_mul_right (e.trans s) pos.le
  intro l
  constructor <;> intro t z zl
  · obtain ⟨b,lb,bz⟩ := exists_between zl
    filter_upwards [t b lb,(h b).eventually (gt_mem_nhds bz),eq,p] with i s e d pos
    rw [d]
    exact (mul_lt_mul_of_pos_right s pos).trans e
  obtain ⟨b,lb,bz⟩ := exists_between zl
  filter_upwards [t b lb,(h z).eventually (lt_mem_nhds bz),eq,p] with i s e d pos
  rw [d] at s
  exact lt_of_mul_lt_mul_right (s.trans e) pos.le

end SameBounds

theorem plain_cost_bounds {S : Set ℕ} {q C D : ℕ → ℕ}
    (inc : StrictMono q) (range : Set.range q = {p : ℕ | p.Prime ∧ p ∈ S})
    (cost : ∀ᶠ m in atTop, D m = ∏ i ∈ Finset.range m, q i) (pnt : PrimorialLaw C) :
    SameBounds (primes S).plain (WitnessScale C D) := by
  apply (prefix_envelope inc range).bounds.trans
  apply SameBounds.times pnt
  filter_upwards [cost,eventually_gt_atTop (1:ℕ)] with m he hm
  have mp : 0 < m := Nat.zero_lt_of_lt hm
  have lp : 0 < log m := Real.log_pos (by exact_mod_cast hm)
  have eq : log (D m : ℝ) / (2*m) = avg q m := by
    rw [he,Nat.cast_prod,Real.log_prod,avg]
    · simp only [div_eq_mul_inv,← Finset.sum_mul]
      ring
    intro i _
    have h : (q i).Prime ∧ q i ∈ S := by
      change q i ∈ {p : ℕ | p.Prime ∧ p ∈ S}
      exact range ▸ Set.mem_range_self i
    exact_mod_cast h.1.ne_zero
  rw [WitnessScale,eq,scale,Real.exp_sub,Real.exp_add,Real.exp_add]
  field_simp

theorem plain_cost_limit {S : Set ℕ} {q C D : ℕ → ℕ}
    (inc : StrictMono q) (range : Set.range q = {p : ℕ | p.Prime ∧ p ∈ S})
    (cost : ∀ᶠ m in atTop, D m = ∏ i ∈ Finset.range m, q i) (pnt : PrimorialLaw C) (d : ℝ) :
    Tendsto (primes S).plain atTop (𝓝 d) ↔ Tendsto (WitnessScale C D) atTop (𝓝 d) :=
  (plain_cost_bounds inc range cost pnt).limit d

end
assert_kernel_only SameBounds.trans
assert_kernel_only SameBounds.close
assert_kernel_only SameBounds.times
assert_kernel_only plain_cost_bounds
assert_kernel_only plain_cost_limit
end TetraStereo.Combinatorics.Universal.Erasure
