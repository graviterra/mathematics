import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphRank

/-! # Every disconnected active subgraph on a complete graph admits aliases -/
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

open ExchangeLaw Tuning
variable [Fintype ι] {Y} {f : Ω → ℝ} {w r h v Δ : ℝ}

theorem pair_arrays (hh : 0 < h) (hm : 0 < ∑ i, B.mass i)
    (hn : ∃ i, f i ≠ 0) :
    ∃ w v r t : ℝ, Negative h w ∧ Negative h v ∧ 0 < v^2 - w^2 ∧
      r * (∑ i, B.mass i) = w^2 ∧ t * B.size f = w^2 - v^2 ∧
      (∀ i, 0 < B.array B.mass r i) ∧ ∀ i, 0 < (B.array B.mass r + B.array f t) i := by
  let M := ∑ i, B.mass i
  let m := fun i => B.mass (B.l i) * B.mass (B.r i)
  let b := fun i => f (B.l i) * f (B.r i) / B.size f
  obtain ⟨n,hn'⟩ := Tuning.complete hh hm m b (fun i => mul_pos (B.mass_pos _) (B.mass_pos _))
  let s := Real.pi/h
  let w := s * (2*index n+1)
  let v := w+2*s
  obtain ⟨hw,hv,hΔ,hk⟩ := hn' n le_rfl
  refine ⟨w,v,w^2/M,(w^2-v^2)/B.size f,hw,hv,hΔ,div_mul_cancel₀ _ hm.ne',
    div_mul_cancel₀ _ (B.size_pos hn).ne',?_,?_⟩
  · intro i
    change 0 < w^2/M * B.mass (B.l i) * B.mass (B.r i)
    exact mul_pos (mul_pos (div_pos (pow_pos hw.1 _) hm) (B.mass_pos _)) (B.mass_pos _)
  · intro i
    have e : (B.array B.mass (w^2/M) + B.array f ((w^2-v^2)/B.size f)) i =
        w^2*m i/M - (v^2-w^2)*b i := by
      simp only [Pi.add_apply,array,m,b]
      ring
    rw [e]
    exact (hk i).2

theorem rivals [Nontrivial Y] (all : B.Full) (p : ι → Stretch) (hd : ¬B.Spans p)
    (hh : 0 < h) :
    ∃ q s : ι → Stretch, (∀ i, (q i).a = (p i).a ∧ (s i).a = (p i).a ∧
      (q i).k * (q i).rest = (p i).k * (p i).rest ∧ (s i).k * (s i).rest = (p i).k * (p i).rest ∧
      (0 < (q i).rest ↔ 0 < (p i).rest) ∧ (0 < (s i).rest ↔ 0 < (p i).rest)) ∧
      Stretch.force (B.edge Y) q ≠ Stretch.force (B.edge Y) s ∧
      observation (Stretch.force (B.edge Y) q) {h} = observation (Stretch.force (B.edge Y) s) {h} := by
  obtain ⟨hm,f,hs,hn,hi⟩ := B.cut p hd
  obtain ⟨w,v,r,t,hw,hv,hΔ,er,et,hk,hj⟩ := B.pair_arrays hh hm hn
  let k := B.array B.mass r
  let j := k + B.array f t
  let q := fun i => adjust (p i) (k i) (hk i)
  let s := fun i => adjust (p i) (j i) (hj i)
  let J := B.edge Y
  have eq (x : Pos Ω Y) : Stretch.force J s x - Stretch.force J q x = B.spring Y (B.array f t) x := by
    rw [show Stretch.force J s x - Stretch.force J q x = B.spring Y j x - B.spring Y k x from
      difference p k j hk hj x,B.add k (B.array f t),ContinuousLinearMap.add_apply,add_sub_cancel_left]
  refine ⟨q,s,fun i => ⟨rfl,rfl,amplitude _ _ _,amplitude _ _ _,pattern _ _ _,pattern _ _ _⟩,?_,?_⟩
  · intro he
    obtain ⟨z,hz⟩ := B.nonzero (Y := Y) hn
    have ne := eq (B.pulse f z)
    rw [he,sub_self,B.on_pulse all hs,et] at ne
    exact smul_ne_zero (sub_ne_zero.mpr (sub_pos.mp hΔ).ne) hz ne.symm
  apply common (Stretch.split J q) (Stretch.split J s)
  intro x
  rw [← neg_sub,eq,B.rank all hs]
  apply Submodule.neg_mem
  apply Submodule.subset_span
  let z := t • ∑ i, (B.c i*f i) • x i
  refine ⟨⟨B.dark hi k hk z,w,hw,B.baseline all er hs z⟩,⟨B.dark hi j hj z,v,hv,?_⟩⟩
  change B.spring Y (k + B.array f t) (B.pulse f z) = -(v^2) • B.pulse f z
  rw [B.add,ContinuousLinearMap.add_apply,B.on_pulse all hs,et,B.baseline all er hs]
  module

assert_kernel_only pair_arrays
assert_kernel_only rivals
end Network
end TetraStereo.Engine.RingSaddle.Passage
end
