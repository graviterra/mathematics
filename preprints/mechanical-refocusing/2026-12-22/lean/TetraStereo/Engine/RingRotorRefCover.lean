import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefChart

/-!
# A finite bound for exact local accessibility
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}


theorem Spans.finish {hc : Complete F} (hs : Spans hc h R x)
    (hd : ContDiff ℝ 1 F) (hu : Work F U) (k : ℕ)
    (c : Charts R x n A) (hk : Module.finrank ℝ A.ker ≤ k) :
    Reaches R x (n+k) := by
  induction k generalizing n A with
  | zero =>
    have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    exact ⟨n,le_rfl,c.covers (LinearMap.ker_eq_bot_iff_range_eq_top.mp he)⟩
  | succ k ih =>
    by_cases ha : A.range = ⊤
    · exact ⟨n,by omega,c.covers ha⟩
    obtain ⟨p,v,hv,ho⟩ := hs.new_column hd hu ha
    obtain ⟨l,hl⟩ := raise_column ha hv
    have lt := Submodule.finrank_lt_finrank_of_lt hl
    rw [show n + k.succ = n + 1 + k by omega]
    exact ih (c.via hd p v l ho) (by omega)

/-- At most twice the dimension in observed edges. There is no regularity
assumption on the relation, and no individual launch need have full rank. -/
theorem Spans.reaches {hc : Complete F} (hs : Spans hc h R x)
    (hd : ContDiff ℝ 1 F) (hu : Work F U) :
    Reaches R x (Module.finrank ℝ X) := by
  simpa using hs.finish hd hu (Module.finrank ℝ X) (Charts.stay R x) (Submodule.finrank_le _)

assert_kernel_only Spans.finish
assert_kernel_only Spans.reaches

end TetraStereo.Engine.RingSaddle.Passage
end
