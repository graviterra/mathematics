import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefJetCoefficients
import TetraStereo.Engine.RingRotorRefDeltaModes

/-!
# Seven derivatives at one launch decide equality of the entire survey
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

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {P : X →L[ℝ] X}

variable {j : ℕ} {s : ℝ} {S : X →L[ℝ] X}
    {N : ℝ → X → X} {W : Submodule ℝ X}

/-- Exact equivalence of a labelled order-seven jet at the origin
and a pooled, velocity-free, closed endpoint report over all launches.
No nonresonance, positive definiteness or simple spectrum assumption. -/
theorem PairTests.seventh [Nontrivial Y] (p : PairTests J)
    (he : ∀ i, (e i).J = J i) (hf : ∀ i, (f' i).J = J i)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) :
    observation (mixed I e H) L = observation (mixed I' f' P) L ↔
      ∀ t ∈ L, SameJet ((mixed_split I e H hh).complete.atTime |t|)
        ((mixed_split I' f' P hp).complete.atTime |t|) := by
  have r := mixed_split I e H hh
  have s := mixed_split I' f' P hp
  have a := mixed_analytic I e H
  have b := mixed_analytic I' f' P
  have c := mixed_cubic I e H
  have g := mixed_cubic I' f' P
  constructor
  · intro ho t ht
    have ha : |t| ∈ AddSubgroup.closure L := by
      have hm := AddSubgroup.subset_closure ht
      rcases le_total 0 t with h₁|h₁
      · rwa [abs_of_nonneg h₁]
      · rw [abs_of_nonpos h₁]
        exact (AddSubgroup.closure L).neg_mem hm
    have hv := (r.generated_iff s.complete s.regular s.work).mp ho |t| (subset_closure ha)
    rw [hv]
    intro i _
    rfl
  intro hj
  obtain ⟨hw,hp'⟩ := r.resonance_of_jets s c g a b hl hn hj
  have eq : quiet (H+detector I e) (detector I e) L =
      quiet (P+detector I' f') (detector I' f') L := by
    rw [quiet_eq_span r.symm hl hn,quiet_eq_span s.symm hl hn]
    exact hw
  have terms (x : X) := three_coefficients c g r a s.complete b hl hn hj x
    (fun t => quintic I e t x - quintic I' f' t x)
    ((fifth_continuous _ _ _).sub (fifth_continuous _ _ _)) (fun t => by
      rw [fifth_expansion I e t,fifth_expansion I' f' t,sub_sub_sub_comm,smul_sub])
  have same := p.hidden_moments he hf (fun d hd =>
    ⟨quiet_dark hl hn hd,quiet_dark hl hn (eq ▸ hd)⟩) (fun x => (terms x).2.1)
    (fun x => (terms x).2.2)
  refine (r.spectral_iff s (subset_closure hl) hn).mpr
    ⟨hw,(p.recovers he hf).mpr same,fun x => ?_,hp'⟩
  have hm := (terms x).1
  rw [same.linearization he hf,quiet_eq_span r.symm hl hn] at hm
  exact hm

assert_kernel_only PairTests.seventh

end TetraStereo.Engine.RingSaddle.Passage
end
