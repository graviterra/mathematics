import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessIsolate

/-! # Weak attachment with arbitrary positive masses -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

def PinRule (S : Finset Ω) (d : Ω) (r : Ω → ℝ) :=
  (∀ i, r i = 1) ∨ ∀ i ∈ B.fresh S d, r (B.neighbor d i) = 0

theorem star (hs : B.Joined S) (hw : ∀ i, 0 < w i) (hd : d ∉ S)
    {c : ι → ℝ} {r : Ω → ℝ} (s : B.Sites S w r) (hr : B.PinRule S d r)
    (eq : ∀ p, ∑ i ∈ B.fresh S d, c i * B.row S w p i = 0) :
    ∀ i ∈ B.fresh S d, c i = 0 := by
  have old (p : Depth Ω) (hp : p.val ≠ 0) :
      ∑ a ∈ S, B.lift S d c a * B.reading S w p.val (B.point a) = 0 := by
    rw [B.lift_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) (eq p)
    rw [B.fresh_row hd hi,if_neg hp]
  have h0 : ∑ a ∈ S, B.lift S d c a * (B.c a ^ 2 + B.c d ^ 2) = 0 := by
    rw [B.lift_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) (eq 0)
    rw [B.fresh_row hd hi,Fin.val_zero,if_pos rfl]
  have hz : ∑ a ∈ S, B.lift S d c a * r a = 0 := by
    rcases hr with h|h
    · have e := B.zero_row hs hw old
      simp only [pin,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        ← Finset.sum_mul] at h0 e
      simp only [h,mul_one]
      have ze : (∑ a ∈ S, B.lift S d c a) * (B.c d ^ 2 + (B.total S)⁻¹) = 0 := by
        linear_combination h0 - e
      have pos := B.pos d
      have nn : 0 ≤ B.total S := Finset.sum_nonneg fun i _ => (B.mass_pos i).le
      exact (mul_eq_zero.mp ze).resolve_right (by positivity)
    rw [B.lift_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi,mul_zero]
  intro i hi
  rw [← B.lift_at hi c]
  exact s.positive B hs hw hz old _ (B.corner hi).1

theorem attach (hs : B.Joined S) (hd : d ∉ S) {r : Ω → ℝ} (hr : B.PinRule S d r)
    (old : Often fun w => B.Pairs S w) (sites : Often fun w => B.Sites S w r) :
    Often fun w => B.Pairs (insert d S) w := by
  obtain ⟨w,hw,a,s⟩ := (old.and sites).pick
  apply B.often_pairs (w := B.part S w)
  intro c eq
  have e (p q : Depth Ω) :
      ∑ i ∈ B.edges (insert d S), c i * B.row S w p i * B.row S w q i = 0 := by
    simpa only [row,reading,B.block_reduce (Finset.subset_insert d S)] using eq p q
  have z := B.star (c := c) hs hw hd s hr
    (fun p => B.contract hs hw hd (c := fun i => c i * B.row S w p i) (e p))
  have o := a c (fun p q => by
    have r := e p q
    rw [B.decompose,Finset.sum_eq_zero (s := B.fresh S d)
      (fun i hi => by rw [z i hi,zero_mul,zero_mul]),zero_add] at r
    exact r)
  intro i hi
  by_cases h : i ∈ B.edges S
  · exact o i h
  exact z i (Finset.mem_sdiff.mpr ⟨hi,h⟩)

theorem attach_proper (hs : B.Joined S) (hd : d ∉ S) (ha : a ∈ S) (gap : ¬ B.Adj d a)
    (old : Often fun w => B.Pairs S w) :
    Often fun w => B.Pairs (insert d S) w := by
  apply B.attach hs hd (r := Pi.single a 1) _ old (B.rooted hs ha)
  right
  intro i hi
  apply Pi.single_eq_of_ne
  intro he
  apply gap
  rw [← he]
  exact ⟨i,(B.corner hi).2⟩

assert_kernel_only PinRule
assert_kernel_only star
assert_kernel_only attach
assert_kernel_only attach_proper
end TetraStereo.Engine.RingSaddle.Passage.Network
end
