import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphCut

/-! # A rank-one retuning for all complete graphs -/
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

def pulse (f : Ω → ℝ) (z : Y) : Pos Ω Y := WithLp.toLp 2 fun v => (B.c v*f v) • z
def size (f : Ω → ℝ) := ∑ i, (B.c i*f i)^2

omit [Fintype ι] in
theorem size_pos (hn : ∃ i, f i ≠ 0) : 0 < B.size f := by
  obtain ⟨i,hi⟩ := hn
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
    (mul_ne_zero (B.pos i).ne' hi)⟩

omit [Fintype ι] [Fintype Ω] [FiniteDimensional ℝ Y] in
theorem nonzero [Nontrivial Y] (hn : ∃ i, f i ≠ 0) : ∃ z : Y, B.pulse f z ≠ 0 := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  refine ⟨y,fun e => ?_⟩
  exact smul_ne_zero (mul_ne_zero (B.pos i).ne' hi) hy
    (congrArg (fun x : Pos Ω Y => x i) e)

theorem baseline (all : B.Full) (hh : r*(∑ i, B.mass i) = w^2)
    (hs : ∑ i, f i = 0) (z : Y) :
    B.spring Y (B.array B.mass r) (B.pulse f z) = -(w^2) • B.pulse f z := by
  have e (i) : B.c i * B.mass i * (B.c i*f i) = f i := by
    calc
      _ = B.c i^2*B.mass i*f i := by ring
      _ = _ := by rw [B.unit_mass,one_mul]
  ext v
  rw [B.row all,hh,mul_assoc (w^2),mul_comm (B.mass v),B.unit_mass]
  simp [pulse,smul_smul,e,← Finset.sum_smul,hs]

theorem rank (all : B.Full) (hs : ∑ i, f i = 0) (r : ℝ) (x : Pos Ω Y) :
    B.spring Y (B.array f r) x = B.pulse f (r • ∑ i, (B.c i*f i) • x i) := by
  ext v
  rw [B.row all,hs]
  simp [pulse]

theorem on_pulse (all : B.Full) (hs : ∑ i, f i = 0) (r : ℝ) (z : Y) :
    B.spring Y (B.array f r) (B.pulse f z) = (r*B.size f) • B.pulse f z := by
  rw [B.rank all hs]
  have e : ∑ i, (B.c i*f i) • B.pulse f z i = B.size f • z := by
    simp only [pulse,size,WithLp.ofLp_toLp,smul_smul,sq,Finset.sum_smul]
  rw [e,smul_smul]
  ext i
  change (B.c i*f i) • ((r*B.size f) • z) = (r*B.size f) • ((B.c i*f i) • z)
  rw [smul_comm]

theorem add (k j : ι → ℝ) :
    B.spring Y (k+j) = B.spring Y k + B.spring Y j := by
  simp only [spring,linearBonds,Pi.add_apply,neg_add,add_smul,Finset.sum_add_distrib]

theorem dark {p : ι → Stretch}
    (hi : ∀ i, 0 < (p i).rest → B.c (B.l i)^2*f (B.l i) = B.c (B.r i)^2*f (B.r i))
    (k : ι → ℝ) (hk : ∀ i, 0 < k i) (z : Y) :
    Stretch.test (B.edge Y) (fun i => adjust (p i) (k i) (hk i)) (B.pulse f z) = 0 := by
  rw [Stretch.test_iff]
  intro i he
  rw [B.edge_apply,sub_eq_zero]
  change B.c (B.l i) • (B.c (B.l i) * f (B.l i)) • z =
    B.c (B.r i) • (B.c (B.r i) * f (B.r i)) • z
  rw [smul_smul,smul_smul,← mul_assoc,← mul_assoc,← sq,← sq,hi i ((pattern _ _ _).mp he)]

assert_kernel_only pulse
assert_kernel_only size
assert_kernel_only size_pos
assert_kernel_only nonzero
assert_kernel_only baseline
assert_kernel_only rank
assert_kernel_only on_pulse
assert_kernel_only add
assert_kernel_only dark
end Network
end TetraStereo.Engine.RingSaddle.Passage
end
