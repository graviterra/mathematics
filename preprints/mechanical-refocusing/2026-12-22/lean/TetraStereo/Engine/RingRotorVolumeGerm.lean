import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeNorm

/-!
# Local data at the zero-displacement zero-budget report
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

variable {D : Set X} {B C : ℝ}

/-- A budget observation may include a limit point of trials. Negative
budgets remain impossible. -/
theorem nonnegative {r : ℝ} (h : r ∈ limit (travel F L) x y) : 0 ≤ r := by
  have hs : closure (possible (travel F L)) ⊆ {p : Ticket X | 0 ≤ p.2.2} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    rintro ⟨a,b,r⟩ ⟨k,hk,hk'⟩
    exact (travel_nonneg a b k hk).trans hk'.le
  exact @hs (x,y,r) h

def LocalView (F G : X → X) (L M : Set ℝ) (D : Set X) (B : ℝ) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ r < B, (x,y,r) ∈ observation F L ↔ (x,y,r) ∈ observation G M

/-- Only the germ at the stationary, zero-budget report is needed. -/
def SameGerm (F G : X → X) (L M : Set ℝ) (x : X) :=
  ∀ᶠ p in 𝓝 (x,x,(0:ℝ)), p ∈ observation F L ↔ p ∈ observation G M

theorem SameGerm.localize (he : SameGerm F G L M x) :
    ∃ r > (0:ℝ), LocalView F G L M (Metric.ball x r) r := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r,hr,?_⟩
  intro w hw y hy s hs
  by_cases h' : 0 ≤ s
  · apply h
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_nonneg h']
    exact ⟨hw,hy,hs⟩
  · exact ⟨fun e => (h' (nonnegative (F := F) (L := L) (x := w) (y := y) e)).elim,
      fun e => (h' (nonnegative (F := G) (L := M) (x := w) (y := y) e)).elim⟩

theorem LocalView.costs (he : LocalView F G L M D B) (hu : Work F U) (hv : Work G V)
    (hx : x ∈ D) (hy : y ∈ D) (e : Edge (limit (travel F L)) x y)
    (h : cost (limit (travel F L)) x y < B) :
    Edge (limit (travel G M)) x y ∧
    cost (limit (travel F L)) x y = cost (limit (travel G M)) x y := by
  obtain ⟨k,hk,hk'⟩ := exists_lt_of_csInf_lt e h
  have hi (r : ℝ) (hr : r < B) : r ∈ limit (travel F L) x y ↔ r ∈ limit (travel G M) x y :=
    he x hx y hy r hr
  exact ⟨⟨k,(hi k hk').mp hk⟩,low_cost ((hu.limit L).lower _ _)
    ((hv.limit M).lower _ _) hi hk hk'⟩

theorem LocalView.bias_eq (he : LocalView F G L M D B) (hu : Work F U) (hv : Work G V)
    (hx : x ∈ D) (hy : y ∈ D) (e : link (limit (travel F L)) B x y) :
    bias (limit (travel F L)) x y = V y - V x := by
  obtain ⟨h,hc⟩ := he.costs hu hv hx hy e.1 e.2.2.1
  have hd := (he.costs hu hv hy hx e.2.1 e.2.2.2).2
  rw [bias,hc,hd]
  exact (hv.limit M).difference h

theorem LocalView.passes (he : LocalView F G L M D B) (hu : Work F U) (hv : Work G V) :
    Tests (limit (travel F L)) D B 0 V := by
  intro z hz x hx y hy p q
  rw [he.bias_eq hu hv hz hy q,he.bias_eq hu hv hz hx p]
  rw [show V y - V z - (V x - V z) - (V y - V x) = 0 by ring,norm_zero,zero_mul]


variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem SameGerm.force (he : SameGerm F G L M x) (hl : Returns L)
    (hc : Complete F) (hf : ContDiff ℝ 1 F) (hu : Work F U)
    (hb : Confined U) (hg : Continuous G) (hv : Work G V) : F x = G x := by
  obtain ⟨r,hr,h⟩ := he.localize
  have hd := (force_norm hl hc hf hu hb hg hv Metric.isOpen_ball (convex_ball x r)
    hr le_rfl).mp (h.passes hu hv) x (Metric.mem_ball_self hr)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hd)


assert_kernel_only nonnegative
assert_kernel_only SameGerm.localize
assert_kernel_only LocalView.costs
assert_kernel_only LocalView.bias_eq
assert_kernel_only LocalView.passes
assert_kernel_only SameGerm.force

end TetraStereo.Engine.RingSaddle.Passage
end
