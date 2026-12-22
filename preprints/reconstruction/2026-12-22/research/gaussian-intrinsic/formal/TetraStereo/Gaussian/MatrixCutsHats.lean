import TetraStereo.Gaussian.MatrixCutsFinite
import TetraStereo.Gaussian.ShearHatCuts

/-!
# Graviterra — arbitrary prefix matrices act on every weighted cut

Equal records imply equal output cosets. The negligible size of the
record then gives forward containment of the lifted cut, without
injectivity or a lower bound on the operator's rank.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear Filter Topology Hat

theorem maps_of_record {S : Hat.System} {J : Type} [Fintype J] (T : Operators S) (P : Label S J)
    {B : ℕ → Type} [∀ n, Finite (B n)] (f : ∀ n, (J → S.V n) → B n)
    (small : Tendsto (fun n => size (S.V n) (B n)) (along S) (𝓝 0))
    (record : ∀ n x y, x ∈ P n → y ∈ P n → f n x = f n y →
      tupleMap J (T n) (x-y) ∈ P n) :
    tupleMap J (liftEnd S T) '' hat P ⊆ hat P := by
  rintro _ ⟨_, ⟨g,hg,rfl⟩, rfl⟩
  let v : Bundle S J := fun n w => tupleMap J (T n) (g n w)
  change vector S J v ∈ hat P
  apply (mem_hat P v).mpr
  apply (tiny_range S (fun n w => f n (g n w)) small).observe
  intro n w z e
  rw [residue_eq]
  unfold v
  rw [← map_sub]
  exact record _ _ _ (hg n w) (hg n z) e

theorem frame {I : Type} [Fintype I] [Nonempty I] (F : Cuts I) (J : Type)
    [Fintype J] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (T : (n : ℕ) → AddMonoid.End (Core n))
    (h : ∀ n h, MatrixAt (N := depth n) (m := slots n) h (T n)) :
    tupleMap J (liftEnd (gaussian I u hu) (fun n => repeatFrame I (T n))) ''
      hat (frameCut F J u hu) ⊆ hat (frameCut F J u hu) := by
  refine maps_of_record _ (frameCut F J u hu) (reports F J) (reports_tiny F J u hu) ?_
  intro n x y hx hy e j i
  exact (h n (room n)).safe (F n i) (hx j i) (hy j i) (congrFun (congrFun e j) i)

#print axioms maps_of_record
#print axioms frame

end Graviterra.MatrixCuts
