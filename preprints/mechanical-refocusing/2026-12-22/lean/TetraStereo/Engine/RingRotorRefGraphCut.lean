import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphRow

/-! # The active cut criterion and the mass-normalized invisible direction -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Refocus Generic MeasureTheory
open scoped Topology InnerProductSpace

variable {Ω ι : Type}
namespace Network

variable (B : Network Ω ι)
  (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [Fintype Ω]

def Spans (p : ι → Stretch) : Prop := ∀ S : Set Ω,
  (∀ i, 0 < (p i).rest → (B.l i ∈ S ↔ B.r i ∈ S)) → ∀ v w, v ∈ S → w ∈ S

def mass (v : Ω) := (B.c v ^ 2)⁻¹

omit [Fintype Ω] in
theorem mass_pos (v : Ω) : 0 < B.mass v := inv_pos.mpr (pow_pos (B.pos v) 2)

omit [Fintype Ω] in
theorem unit_mass (v : Ω) : B.c v^2 * B.mass v = 1 :=
  mul_inv_cancel₀ (pow_ne_zero 2 (B.pos v).ne')

theorem cut (p : ι → Stretch) (h : ¬B.Spans p) :
    0 < ∑ v, B.mass v ∧ ∃ f : Ω → ℝ, (∑ v, f v = 0) ∧
      (∃ v, f v ≠ 0) ∧ ∀ i, 0 < (p i).rest →
        B.c (B.l i)^2*f (B.l i) = B.c (B.r i)^2*f (B.r i) := by
  classical
  unfold Spans at h
  push Not at h
  obtain ⟨S,hs,v,w,hv,hw⟩ := h
  have hm : 0 < ∑ i, B.mass i := Finset.sum_pos' (fun i _ => (B.mass_pos i).le)
    ⟨v,Finset.mem_univ _,B.mass_pos v⟩
  let χ := fun v => if v ∈ S then (1:ℝ) else 0
  let m := (∑ u, B.mass u * χ u)/(∑ u, B.mass u)
  let f := fun u => B.mass u * (χ u-m)
  have e (u) : B.c u ^ 2 * f u = χ u - m := by
    rw [show f u = B.mass u * (χ u-m) from rfl,
      ← mul_assoc,B.unit_mass,one_mul]
  refine ⟨hm,f,?_,?_,?_⟩
  · simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,m,mul_div_cancel₀ _ hm.ne',sub_self]
  · by_contra! no
    have eq : χ v = χ w := by
      have a := e v
      have b := e w
      rw [no,mul_zero] at a b
      linarith
    simp [χ,hv,hw] at eq
  · intro i hi
    rw [e,e]
    simp only [χ,hs i hi]

variable [Fintype ι] {p : ι → Stretch} {L M : Set ℝ} {h : ℝ}

theorem connected (hs : B.Spans p) (hl : h ∈ L) (hn : h ≠ 0) :
    quiet (Stretch.stiffness (B.edge Y) p) (Stretch.test (B.edge Y) p) L = ⊥ := by
  rw [quiet_eq_span (Stretch.split _ _).symm hl hn]
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro x ⟨w,hx⟩
  let c (v : Ω) := B.c v • x v
  have e : ∀ i, 0 < (p i).rest → c (B.l i) = c (B.r i) :=
    fun i hi => sub_eq_zero.mp ((Stretch.test_iff _ p x).mp hx.dark i hi)
  have a (i) : B.edge Y i x = 0 := by
    rw [edge_apply,sub_eq_zero]
    exact hs {v | c (B.l i) = c v} (fun j hj => by simp only [mem_setOf_eq,e j hj])
      (B.l i) (B.r i) rfl
  have he := hx.mode
  simp only [Stretch.stiffness,linearBonds_apply,assembled,a,smul_zero,map_zero,
    Finset.sum_const_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hx.positive.ne'))

theorem connected_recovery (hs : B.Spans p) (hl : h ∈ closure L) (hn : h ≠ 0)
    {G : Pos Ω Y → Pos Ω Y} {V : Pos Ω Y → ℝ} (hw : Work G V)
    (ho : observation (Stretch.force (B.edge Y) p) L = observation G M) :
    Stretch.force (B.edge Y) p = G := by
  funext x
  have e := (Stretch.split _ _).hidden hw ho x
  rw [B.connected Y hs hl hn] at e
  exact sub_eq_zero.mp e

assert_kernel_only Spans
assert_kernel_only mass
assert_kernel_only mass_pos
assert_kernel_only unit_mass
assert_kernel_only cut
assert_kernel_only connected
assert_kernel_only connected_recovery
end Network
end TetraStereo.Engine.RingSaddle.Passage
end
