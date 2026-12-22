import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesTickets

/-! # Quantitative potential growth from crossings at unlabelled times -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Cycles

open Set Real Filter Endpoint Refocus
open scoped Topology InnerProductSpace

variable {f : ℝ → ℝ} {q v : ℝ → ℝ} {a b c t k : ℝ}
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {d : X} {Q V : ℝ → X}

variable {h : ℝ}

/-- A crossing at a possibly very long, negative or unknown time gives
a first hit of b within a single period of the modulus. -/
theorem hit (cq : Continuous q) (p : Function.Periodic (fun r => |q r|) h)
    (hh : 0 < h) (hb : 0 ≤ b) (ha : b < q 0) (ht : q t < 0) :
    ∃ u ∈ Ioc 0 h, q u = b ∧ ∀ x ∈ Ioo 0 u, b < q x := by
  obtain ⟨s,zs⟩ : ∃ s, q s = 0 := by
    rcases le_total 0 t with e|e
    · obtain ⟨s,_,hs⟩ := intermediate_value_Icc' e cq.continuousOn ⟨ht.le,hb.trans ha.le⟩
      exact ⟨s,hs⟩
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc e cq.continuousOn ⟨ht.le,hb.trans ha.le⟩
    exact ⟨s,hs⟩
  let c := s - (⌊s/h⌋:ℝ)*h
  have hc : c ∈ Icc 0 h := by
    have l := (le_div_iff₀ hh).mp (Int.floor_le (s/h))
    have u := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (s/h))
    dsimp [c]; constructor <;> linarith
  have eq : |q c| = |q s| := p.sub_int_mul_eq _
  rw [zs,abs_zero,abs_eq_zero] at eq
  have cl : IsClosed {x | q x ≤ b} := isClosed_le cq continuous_const
  obtain ⟨u,⟨iu,zu⟩,least⟩ := (isCompact_Icc.inter_right cl).exists_isLeast
    (show (Icc 0 h ∩ {x | q x ≤ b}).Nonempty from ⟨c,hc,eq.le.trans hb⟩)
  have hu : 0 < u := iu.1.lt_of_ne (by rintro rfl; exact ha.not_ge zu)
  refine ⟨u,⟨hu,iu.2⟩,?_,fun x hx => lt_of_not_ge (fun ex =>
    hx.2.not_ge (least ⟨⟨hx.1.le,hx.2.le.trans iu.2⟩,ex⟩))⟩
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' hu.le cq.continuousOn (show b ∈ Icc (q u) (q 0)
    from ⟨zu,ha.le⟩)
  rwa [le_antisymm hr.2 (least ⟨⟨hr.1,hr.2.trans iu.2⟩,er.le⟩)] at er

def growth (V : ℝ → ℝ) (h b a E : ℝ) : Prop :=
  V b ≤ E ∧ (MonotoneOn V (Ici 0) → (a-b)^2 ≤ 2*h^2*(E-V b))

theorem crossing {V : ℝ → ℝ} (m : Motion f q v) (work : Work f V)
    (p : Function.Periodic (fun r => |q r|) h)
    (hh : 0 < h) (hb : 0 ≤ b) (ha : b < q 0) (ht : q t < 0)
    (hk : kinetic (v 0) ≤ k) : growth V h b (q 0) (k+V (q 0)) := by
  have cq := continuous_iff_continuousAt.mpr (fun r => (m.position r).continuousAt)
  obtain ⟨u,iu,eu,high⟩ := hit cq p hh hb ha ht
  have ec (s) : (v s)^2/2 + V (q s) ≤ k + V (q 0) := by
    simpa [kinetic,Real.norm_eq_abs] using (m.energy work 0 s).le.trans (add_le_add_left hk _)
  constructor
  · have e := ec u
    rw [eu] at e
    nlinarith
  intro mono
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope q v iu.1 cq.continuousOn (fun r _ => m.position r)
  rw [eu,sub_zero,eq_div_iff iu.1.ne'] at e
  have ve := mono hb (hb.trans (high x hx).le) (high x hx).le
  calc
    _ = (v x)^2 * u^2 := by rw [← mul_pow,e]; ring
    _ ≤ (v x)^2 * h^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ iu.1.le iu.2 _) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_comm ((v x)^2), mul_comm (2:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [ec x]) (sq_nonneg _)

assert_kernel_only hit
assert_kernel_only growth
assert_kernel_only crossing
end TetraStereo.Engine.RingSaddle.Passage.Cycles
end
