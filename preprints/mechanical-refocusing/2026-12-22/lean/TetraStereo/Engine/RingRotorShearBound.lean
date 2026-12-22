import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorShearEscape

/-!
# An individual bounded fibre rules out every hidden conservative direction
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

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ}

variable {P : X × X → X × X} {A : X → X} {h : ℝ}

open Endpoint


/-- One bounded fibre per starting configuration suffices. -/
def OneFibre (P : X × X → X × X) := ∀ x : X,
  ∃ (p : X) (B : ℝ), ∀ v : X, (P (x,v)).1 = (P (x,p)).1 → ‖v‖ ≤ B

theorem OneFibre.annihilates (hs : OneFibre P) (ha : Carries P A) : A = 0 := by
  funext x
  obtain ⟨p,B,hb⟩ := hs x
  by_contra hx
  have hn : 0 < ‖A x‖ := norm_pos_iff.mpr hx
  obtain ⟨s,hs⟩ := exists_gt ((B + ‖p‖)/‖A x‖)
  have he := congrArg Prod.fst (ha (x,p) s)
  have hm := hb (p + s • A x) he
  have ht := (div_lt_iff₀ hn).mp hs
  have k := norm_sub_le (p + s • A x) p
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at k
  exact (ht.trans_le ((mul_le_mul_of_nonneg_right (le_abs_self _) hn.le).trans k)).not_ge
    (add_le_add_left hm _)

theorem SmallTail.controls (hg : SmallTail F h) (hh : 0 < h) (hf : Continuous F)
    (hc : Complete F) : OneFibre (hc.atTime h) := by
  intro x
  obtain ⟨b,hb⟩ := hg x
  refine ⟨0,(3 * ‖(hc.atTime h (x,0)).1 - x‖ + 4*b) / (2*h),fun v hv => ?_⟩
  have k := fibre_bound hf (hc.run (x,v)) hh (b := b) (fun y => by rw [hc.start]; exact hb _)
  rw [hc.start] at k
  rw [le_div_iff₀ (by positivity : 0 < 2*h), ← hv]
  change ‖v‖ * _ ≤ 3 * ‖(hc.flow (x,v) h).1 - x‖ + 4*b
  dsimp only at k
  linarith only [k]

variable [FiniteDimensional ℝ X]

theorem OneFibre.recovers (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hl : h ∈ closure L)
    (hs : OneFibre (hc.atTime h)) (he : observation F L = observation G M) : F = G :=
  sub_eq_zero.mp (hs.annihilates (hidden_force hc hf hu hv hl he))

theorem SmallTail.recovers (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hl : h ∈ closure L) (hh : 0 < h)
    (hg : SmallTail F h) (he : observation F L = observation G M) : F = G :=
  (hg.controls hh hf.continuous hc).recovers hc hf hu hv hl he

assert_kernel_only OneFibre.annihilates
assert_kernel_only SmallTail.controls
assert_kernel_only OneFibre.recovers
assert_kernel_only SmallTail.recovers

end TetraStereo.Engine.RingSaddle.Passage
end
