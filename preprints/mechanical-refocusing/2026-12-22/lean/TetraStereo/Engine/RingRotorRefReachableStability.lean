import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReachableReports

/-!
# Error accumulation along observed pairs

The count is in common-source pairs. A per-pair error enters once, a
per-bias error twice, and a per-directional-cost error four times.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus
open scoped Topology

variable {Y : Type} {R : Y → Y → Prop} {a b : Y} {n : ℕ} {ε B : ℝ}
  {S P : Spectrum Y} {D : Set Y} {U V : Y → ℝ}

theorem Route.telescope (e : Route R a n b) (w : Y → ℝ)
    (hw : ∀ ⦃z x y⦄, R z x → R z y → |w y - w x| ≤ ε) :
    |w b - w a| ≤ n*ε := by
  induction e with
  | stay => simp
  | @via n x z y _ hx hy ih =>
    calc
      _ ≤ |w y - w x| + |w x - w a| := abs_sub_le _ _ _
      _ ≤ ε + n*ε := add_le_add (hw hx hy) ih
      _ = ↑(n+1)*ε := by rw [Nat.cast_add,Nat.cast_one]; ring

/-- Uniform absolute error on two differences of directional costs. -/
def PairError (S : Spectrum Y) (D : Set Y) (B ε : ℝ) (V : Y → ℝ) :=
  ∀ ⦃z x y⦄, Reported S D B z x → Reported S D B z y →
    |(bias S z y - bias S z x) - (V y - V x)| ≤ ε

def BiasError (S : Spectrum Y) (D : Set Y) (B ε : ℝ) (V : Y → ℝ) :=
  ∀ ⦃x y⦄, Reported S D B x y → |bias S x y - (V y - V x)| ≤ ε

theorem BiasError.pairs (he : BiasError S D B ε V) : PairError S D B (2*ε) V := by
  intro z x y hx hy
  have h₁ := abs_le.mp (he hx)
  have h₂ := abs_le.mp (he hy)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem BiasError.of_costs (hp : Reversible P V)
    (he : ∀ ⦃x y⦄, Reported S D B x y → Edge P x y ∧ |cost S x y - cost P x y| ≤ ε) :
    BiasError S D B (2*ε) V := by
  intro x y h
  obtain ⟨hx,hy,e,e',a,a'⟩ := h
  obtain ⟨g,hg⟩ := he ⟨hx,hy,e,e',a,a'⟩
  have h₁ := abs_le.mp hg
  have h₂ := abs_le.mp (he (x := y) (y := x) ⟨hy,hx,e',e,a',a⟩).2
  rw [bias,← hp.difference g]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Reaches.stability [TopologicalSpace Y] (h : Reaches (Reported S D B) a n)
    (hs : Reversible S U) (he : PairError S D B ε V) (hε : 0 ≤ ε) :
    ∀ᶠ y in 𝓝 a, |(U-V) y - (U-V) a| ≤ n*ε := by
  have eq : ∀ ⦃z x y⦄, Reported S D B z x → Reported S D B z y →
      |(U-V) y - (U-V) x| ≤ ε := by
    intro z x y hx hy
    have hxy := he hx hy
    rw [bias,bias,hs.difference hy.2.2.1,hs.difference hx.2.2.1] at hxy
    convert hxy using 2
    simp only [Pi.sub_apply]
    ring
  obtain ⟨m,hm,h'⟩ := h
  exact h'.mono fun _ e => (e.telescope (U-V) eq).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hε)

theorem Reaches.cost_stability [TopologicalSpace Y] (h : Reaches (Reported S D B) a n)
    (hs : Reversible S U) (hp : Reversible P V)
    (he : ∀ ⦃x y⦄, Reported S D B x y → Edge P x y ∧ |cost S x y - cost P x y| ≤ ε)
    (hε : 0 ≤ ε) : ∀ᶠ y in 𝓝 a, |(U-V) y - (U-V) a| ≤ 4*n*ε := by
  have hr := h.stability hs (BiasError.of_costs hp he).pairs (by positivity)
  rwa [show 4*(n:ℝ)*ε = n*(2*(2*ε)) by ring]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h : ℝ} {x : X} {D : Set X}
  {A T : X →L[ℝ] X}

theorem Refocus.Split.rest_stability (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) (hl : h ∈ closure L)
    (hx : F x = 0) (hD : D ∈ 𝓝 x) (hb : 0 < B)
    (he : PairError (limit (travel F L)) D B ε V) (hε : 0 ≤ ε) :
    ∀ᶠ y in 𝓝 x, |(U-V) y - (U-V) x| ≤
      (min (Module.finrank ℝ X) (1 + Module.finrank ℝ (verticalBlock r.complete h (x,0)).ker) : ℕ)*ε :=
  (r.reaches_rest_reports ha hh hq hl hx hD hb).stability (r.work.limit L) he hε

omit [FiniteDimensional ℝ X] in
theorem LocalView.zero_error (he : LocalView F G L M D B) (hu : Work F U) (hv : Work G V) :
    PairError (limit (travel F L)) D B 0 V := by
  have e : BiasError (limit (travel F L)) D B 0 V := by
    intro y z h
    rw [he.bias_eq hu hv h.1 h.2.1 h.2.2,sub_self,abs_zero]
  simpa only [mul_zero] using e.pairs

assert_kernel_only Route.telescope
assert_kernel_only BiasError.pairs
assert_kernel_only BiasError.of_costs
assert_kernel_only Reaches.stability
assert_kernel_only Reaches.cost_stability
assert_kernel_only Refocus.Split.rest_stability
assert_kernel_only LocalView.zero_error

end TetraStereo.Engine.RingSaddle.Passage
end
