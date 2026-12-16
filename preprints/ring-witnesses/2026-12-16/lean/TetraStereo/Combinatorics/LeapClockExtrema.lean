import TetraStereo.Combinatorics.LeapClockBalance

/-! # Numerical extrema of bounded oscillations -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

theorem SameBounds.extrema {f : ℝ → ℝ} {g : ℕ → ℝ}
    (h : SameBounds f g) (lo : ∀ᶠ n in atTop, 0 ≤ g n)
    {b : ℝ} (up : ∀ᶠ x in atTop, f x ≤ b) :
    liminf f atTop = liminf g atTop ∧ limsup f atTop = limsup g atTop := by
  have flo : ∀ᶠ x in atTop, -1 ≤ f x := by
    have q := (h.1 0).mpr (fun _ l => lo.mono fun _ u => l.trans_le u)
    exact (q (-1) (by norm_num)).mono fun _ e => e.le
  have gup : ∀ᶠ n in atTop, g n ≤ b+1 := by
    have q := (h.2 b).mp (fun _ l => up.mono fun _ u => u.trans_lt l)
    exact (q (b+1) (by linarith)).mono fun _ e => e.le
  have lf := isBoundedUnder_of_eventually_ge flo
  have uf := isBoundedUnder_of_eventually_le up
  have lg := isBoundedUnder_of_eventually_ge lo
  have ug := isBoundedUnder_of_eventually_le gup
  have lower (a : ℝ) : a ≤ liminf f atTop ↔ a ≤ liminf g atTop := by
    rw [le_liminf_iff uf.isCoboundedUnder_ge lf,le_liminf_iff ug.isCoboundedUnder_ge lg]
    exact h.1 _
  have upper (a : ℝ) : limsup f atTop ≤ a ↔ limsup g atTop ≤ a := by
    rw [limsup_le_iff lf.isCoboundedUnder_le uf,limsup_le_iff lg.isCoboundedUnder_le ug]
    exact h.2 _
  exact ⟨le_antisymm ((lower _).mp le_rfl) ((lower _).mpr le_rfl),
    le_antisymm ((upper _).mpr le_rfl) ((upper _).mp le_rfl)⟩

end
assert_kernel_only SameBounds.extrema
end TetraStereo.Combinatorics.Universal.Erasure
