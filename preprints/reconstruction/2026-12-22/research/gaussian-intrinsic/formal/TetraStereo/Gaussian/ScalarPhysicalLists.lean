import TetraStereo.Gaussian.ScalarRingSystems
import TetraStereo.Gaussian.ScalarFrameField
import TetraStereo.Gaussian.ScalarPhysicalRings

/-!
# Graviterra — simultaneous conjugacy already respects the frame action

For arbitrary lists of rational functions of the shear, requiring the
conjugacy to respect broadcasts does not change existence. This applies
to the raw problem and the completed problem separately. In particular
the witnesses can be made equivariant for the binary frame group.
-/

noncomputable section
namespace Graviterra.Gaussian.Physical

open Function Set Hat Shear ScalarTerms ScalarTable Reconstruction Fold

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V G u hu)] {K J : Type} [Field K]

local notation "R" => Module.End ℚ (V G u hu)

theorem lists (X Y : J → R) :
    ∃ X' Y' : J → R,
      (SameList (raw u hu).finite X Y ↔ SameList (initial u hu) X' Y') ∧
      (SameList (covariant u hu) X Y ↔ SameList (separate u hu) X' Y') ∧
      (∀ j, Uniform (X' j)) ∧ (∀ j, Uniform (Y' j)) := by
  obtain ⟨Φ,p,h⟩ := rings u hu
  exact ⟨Φ ∘ X,Φ ∘ Y,
    Reconstruction.simultaneous (raw u hu).inc (initial_inside u hu) Φ p.injective h X Y,
    Reconstruction.simultaneous (cov u hu).experiment_sub.old (sep u hu).experiment_sub.old
      Φ p.injective p.image X Y,fun j => (p.range _).mp ⟨X j,rfl⟩,
    fun j => (p.range _).mp ⟨Y j,rfl⟩⟩

def readList (ρ : RatFunc K →+* AddMonoid.End (V G u hu)) (x : J → RatFunc K) (j : J) :=
  asLinear (ρ (x j))

theorem joint (ρ : RatFunc K →+* AddMonoid.End (V G u hu))
    (hc : ∀ c, Central (ambient (model G u hu)) (ρ (RatFunc.C c)))
    (hx : ρ RatFunc.X = shear G u hu) (x y : J → RatFunc K) :
    let X := readList u hu ρ x
    let Y := readList u hu ρ y
    (SameList (raw u hu).finite X Y ↔ SameList (initial u hu) X Y) ∧
    (SameList (covariant u hu) X Y ↔ SameList (separate u hu) X Y) := by
  obtain ⟨Φ,p,h⟩ := rings u hu
  have id (z : J → RatFunc K) : Φ ∘ readList u hu ρ z = readList u hu ρ z :=
    funext fun j => p.rational ρ hc hx (z j)
  have a := Reconstruction.simultaneous (raw u hu).inc (initial_inside u hu) Φ p.injective h
    (readList u hu ρ x) (readList u hu ρ y)
  have b := Reconstruction.simultaneous (cov u hu).experiment_sub.old (sep u hu).experiment_sub.old
    Φ p.injective p.image (readList u hu ρ x) (readList u hu ρ y)
  rw [id,id] at a b
  exact ⟨a,b⟩

theorem ordinary_lists (x y : J → RatFunc Dyadic.Field2) :
    let X := readList u hu (shearFunctions G u hu) x
    let Y := readList u hu (shearFunctions G u hu) y
    (SameList (raw u hu).finite X Y ↔ SameList (initial u hu) X Y) ∧
    (SameList (covariant u hu) X Y ↔ SameList (separate u hu) X Y) :=
  joint u hu _ (fun c => by rw [shearFunctions_C]; exact central_ordinary G u hu c)
    (shearFunctions_X G u hu) x y

theorem raw_orbit (c : Dyadic.Field2) :
    SameOldOrbit (raw u hu).finite (shear G u hu) (action G u hu c) ↔
      SameOldOrbit (initial u hu) (shear G u hu) (action G u hu c) := by
  have e := (ordinary_lists u hu (fun _ : Unit => RatFunc.X) (fun _ => RatFunc.C c)).1
  rw [← one_list,← one_list]
  let F := shearFunctions G u hu
  change (SameList (raw u hu).finite (fun _ : Unit => asLinear (F RatFunc.X))
      (fun _ => asLinear (F (RatFunc.C c))) ↔
    SameList (initial u hu) (fun _ : Unit => asLinear (F RatFunc.X))
      (fun _ => asLinear (F (RatFunc.C c)))) at e
  unfold F at e
  rwa [shearFunctions_X,shearFunctions_C] at e

#print axioms lists
#print axioms joint
#print axioms ordinary_lists
#print axioms raw_orbit

end Graviterra.Gaussian.Physical
end
