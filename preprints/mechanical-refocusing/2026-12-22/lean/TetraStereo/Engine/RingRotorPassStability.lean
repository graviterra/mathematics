import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassJitter
import TetraStereo.Engine.RingRotorPassIdentify

/-!
# A two-leg stability bound independent of how late the observation window is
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


variable {ε : ℝ}

/-- A directional reading. The symmetric part of the two costs is immaterial. -/
def bias (S : Spectrum X) (x y : X) := cost S x y - cost S y x

def Near (S T : Spectrum X) (ε : ℝ) : Prop :=
  ∀ x y, Edge S x y → Edge T x y ∧ |bias S x y - bias T x y| ≤ ε

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem Near.pair (h : Near S T ε) (hs : Reversible S U) (ht : Reversible T V)
    (e : Edge S x y) : |(U y - V y) - (U x - V x)| ≤ ε := by
  obtain ⟨e',hd⟩ := h x y e
  unfold bias at hd
  rw [hs.difference e,ht.difference e'] at hd
  convert hd using 2
  ring

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem Near.two (h : Near S T ε) (hs : Reversible S U) (ht : Reversible T V)
    (e : Join S x y) : |(U y - V y) - (U x - V x)| ≤ 2*ε := by
  obtain ⟨z,hx,hy⟩ := e
  have h₁ := abs_le.mp (h.pair hs ht hx)
  have h₂ := abs_le.mp (h.pair hs ht hy)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [InnerProductSpace ℝ X] in
theorem controlled (hd : ∀ x, Dense {y | Join S x y})
    (h : Near S T ε)
    (hs : Reversible S U) (ht : Reversible T V) (hu : Continuous U) (hv : Continuous V)
    (x y : X) : |(U y - V y) - (U x - V x)| ≤ 2*ε := by
  have he : {r | Join S x r} ⊆ {r | |(U r - V r) - (U x - V x)| ≤ 2*ε} :=
    fun _ e => Near.two h hs ht e
  exact (closure_minimal he (isClosed_le (by fun_prop) continuous_const)) (hd x y)

theorem Jitter.stability [FiniteDimensional ℝ X] (hl : Jitter L)
    (hf : Continuous F) (hc : Complete F) (hu : Work F U) (ht : Reversible T V)
    (hv : Continuous V) (h : Near (limit (travel F L)) T ε) (x y : X) :
    |(U y - V y) - (U x - V x)| ≤ 2*ε := by
  refine controlled (S := limit (travel F L)) ?_ h
    ((hu.reverse _).limit hu.diff.continuous travel_nonneg) ht hu.diff.continuous hv x y
  intro w
  apply Dense.mono _ (hl.dense hc hf w)
  rintro r ⟨z,hz,hy⟩
  exact ⟨z,hz.limit,hy.limit⟩


assert_kernel_only Near.pair
assert_kernel_only Near.two
assert_kernel_only controlled
assert_kernel_only Jitter.stability

end TetraStereo.Engine.RingSaddle.Passage
end
