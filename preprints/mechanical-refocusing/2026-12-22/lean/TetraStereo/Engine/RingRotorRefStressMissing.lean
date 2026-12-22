import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStressCuts
import TetraStereo.Engine.RingRotorRefStressSurvey
import TetraStereo.Engine.RingRotorRefAssembly

/-! # A missing rectangle excludes stress even at multiple resonances -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Filter Set Refocus
open scoped Topology InnerProductSpace

variable {X Y ι V Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
  {W : Submodule ℝ X} {g f : ι → Y → Y} {x : X}


namespace Incidence
variable (G : Incidence V J) (P : Rows Q J W)

/-- Coordinate restriction to S detects the whole scalar invisible subspace. -/
def Samples (U : Submodule ℝ (V → ℝ)) (S : Set V) : Prop :=
  ∀ u ∈ U, (∀ v ∈ S, u v = 0) → u = 0

/-- If every projected reading of an edge load vanishes then its site
coordinates are invisible, expressed after multiplication by √m. -/
def Compatible (U : Submodule ℝ (V → ℝ)) : Prop :=
  ∀ w : ι → ℝ, (∀ q, ∑ i, P.d q i * w i = 0) →
    (fun v => ∑ i, G.s v i * w i) ∈ U

theorem missing {U : Submodule ℝ (V → ℝ)} {S T : Set V}
    (h : G.Compatible P U) (hs : Samples U S) (ht : Samples U T)
    (blank : ∀ v ∈ S, ∀ z ∈ T, ∀ i, G.s v i = 0 ∨ G.s z i = 0) : G.Free P := by
  classical
  intro c hc
  let H (v z : V) := ∑ i, G.s z i * (G.s v i * c i)
  have sym (v z : V) : H v z = H z v :=
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have col (v : V) : H v ∈ U := h (fun i => G.s v i * c i) fun q => by
    simpa only [mul_assoc] using hc v q
  have killed (v : V) (hv : v ∈ S) : H v = 0 := by
    apply ht _ (col v)
    intro z hz
    apply Finset.sum_eq_zero
    intro i _
    rcases blank v hv z hz i with e|e <;> simp [e]
  have zero (z : V) : H z = 0 := hs _ (col z) fun v hv => by rw [sym,killed _ hv]; rfl
  intro i
  obtain ⟨v,z,hv,hz,one⟩ := G.simple i
  have e : H v z = 0 := congrFun (zero v) z
  unfold H at e
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at e
  · simpa [hv,hz] using e
  intro j _ hj
  rcases one j hj with eq|eq <;> simp [eq]

theorem line_samples {u : V → ℝ} {v : V} (hv : u v ≠ 0) :
    Samples (Submodule.span ℝ {u}) {v} := by
  intro x hx he
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hc : c*u v = 0 := he v rfl
  rw [(mul_eq_zero.mp hc).resolve_right hv,zero_smul]

theorem missing_pair {u : V → ℝ} {v z : V}
    (h : G.Compatible P (Submodule.span ℝ {u})) (hv : u v ≠ 0) (hz : u z ≠ 0)
    (gap : ∀ i, G.s v i = 0 ∨ G.s z i = 0) : G.Free P :=
  G.missing P h (line_samples hv) (line_samples hz) (by
    rintro _ rfl _ rfl i
    exact gap i)

assert_kernel_only missing
assert_kernel_only missing_pair
end Incidence
end TetraStereo.Engine.RingSaddle.Passage
end
