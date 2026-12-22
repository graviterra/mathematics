import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphBalance

/-! # Arbitrary masses and untouched contrasts yield distinct positive spring assignments -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Refocus Generic MeasureTheory
open scoped Topology InnerProductSpace


namespace Twin
open Network ExchangeLaw Sum Tuning
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {c f σ : α → ℝ} {d g τ : β → ℝ} {M a b w u v h r δ Δ : ℝ}

variable (hc : ∀ i, 0 < c i) (hd : ∀ j, 0 < d j) (p : α × β → Stretch)

theorem twins [Nontrivial Y] (hh : 0 < h)
    (hi : ∀ i j, 0 < (p (i,j)).rest → σ i = 0 ∧ τ j = 0)
    (hs : ∑ i, σ i = 0) (ht : ∑ j, τ j = 0)
    (hx : ∃ i, σ i ≠ 0) (hy : ∃ j, τ j ≠ 0)
    (hl : ∃ i, σ i = 0) (hr : ∃ j, τ j = 0) :
    ∃ q r : α × β → Stretch, (∀ i, (q i).a = (p i).a ∧ (r i).a = (p i).a ∧
      (q i).k * (q i).rest = (p i).k * (p i).rest ∧ (r i).k * (r i).rest = (p i).k * (p i).rest ∧
      (0 < (q i).rest ↔ 0 < (p i).rest) ∧ (0 < (r i).rest ↔ 0 < (p i).rest)) ∧
      Stretch.force ((net hc hd).edge Y) q ≠ Stretch.force ((net hc hd).edge Y) r ∧
      observation (Stretch.force ((net hc hd).edge Y) q) {h} =
        observation (Stretch.force ((net hc hd).edge Y) r) {h} := by
  let a := Real.sqrt (size c σ)
  let b := Real.sqrt (size d τ)
  have ha : 0 < a := Real.sqrt_pos.mpr (size_pos hc hx)
  have hb : 0 < b := Real.sqrt_pos.mpr (size_pos hd hy)
  have ea : a^2 = size c σ := Real.sq_sqrt (size_pos hc hx).le
  have eb : b^2 = size d τ := Real.sq_sqrt (size_pos hd hy).le
  let M := (∑ i, (c i ^ 2)⁻¹) + (∑ j, (d j ^ 2)⁻¹) + 1
  have m1 : 0 ≤ ∑ i, (c i^2)⁻¹ := by positivity
  have m2 : 0 ≤ ∑ j, (d j^2)⁻¹ := by positivity
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨f,hf,ef,cf⟩ := fill hc hl (M := M) (by unfold M; linarith)
  obtain ⟨g,hg,eg,cg⟩ := fill hd hr (M := M) (by unfold M; linarith)
  obtain ⟨w,u,v,Δ,δ,r,hw,hu,hv,e,f',t,hδ,er,hk,hj⟩ := tune hh ha hb hm hf hg σ τ
  let k := table r f g
  let j := k + table δ σ τ
  let q := fun i => adjust (p i) (k i) (hk i)
  let s := fun i => adjust (p i) (j i) (hj i)
  let J := (net hc hd).edge Y
  refine ⟨q,s,fun i => ⟨rfl,rfl,amplitude _ _ _,amplitude _ _ _,pattern _ _ _,pattern _ _ _⟩,?_⟩
  apply paired (Stretch.split J q) (Stretch.split J s) hw hu hv e f' t ha hb hδ
    (L c σ) (R d τ) (nonzero hd hy)
  · intro z
    exact ⟨(hidden hc hd hi k hk z).1,(hidden hc hd hi k hk z).2,hidden hc hd hi j hj z⟩
  · exact baseline hc hd ef eg er cf cg hs ht
  · rw [ea,eb]
    exact cross hc hd hs ht k
  · exact difference p k j hk hj
  · intro x
    exact ⟨_,_,change_of_table hc hd hs ht k x⟩

assert_kernel_only twins
end Twin
end TetraStereo.Engine.RingSaddle.Passage
end
