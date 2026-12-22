import TetraStereo.Gaussian.MatrixSlotsExtension
import TetraStereo.Gaussian.MatrixSlotsFirst
import TetraStereo.Gaussian.MatrixCuts

/-!
# Graviterra — matrix units and field lifts for the Gaussian observations

The same field action preserves the completed observation language
and fixes all adapted frame cuts, even those outside that language.
Its operators have arithmetic graphs, commute with the given shear,
and commute with the entire arithmetic center.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Gaussian Hat Shear ScalarTable

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

local notation "W" => V I u hu
local notation "H" => ambient (model I u hu)
local notation "D" => observed I u hu

theorem at_cut (m : MatrixSlots.Family) (F : Cuts I) (J : Type) [Fintype J] :
    ∀ x ∈ hat (frameCut F J u hu), operation I u hu m ∘ x ∈ hat (frameCut F J u hu) :=
  fun x hx => MatrixCuts.frame F J u hu (single m)
    (fun n h => (first_single m n h).matrix) ⟨x,hx,rfl⟩

variable [Module ℚ W]

theorem at_observation (m : MatrixSlots.Family) : Preserves D (operation I u hu m) :=
  MatrixCuts.preserve I u hu (single m) (first_single m)

theorem observed_in : ScalarTerms.InAmbient H D := ScalarGenerated.incl (data u hu (codes I))

def ring : Subring (AddMonoid.End W) := admissible (observed_in I u hu) (shear I u hu)

theorem operation_mem (m : MatrixSlots.Family) : operation I u hu m ∈ ring I u hu :=
  ⟨operation_graph I u hu m,at_observation I u hu m,operation_shear I u hu m⟩

structure Realization {L : Type} [Field L] (g : L →+* AddMonoid.End W) : Prop where
  faithful : Function.Injective g
  arithmetic : ∀ x, Arithmetic (g x)
  preserves : ∀ x, Preserves D (g x)
  shear_commute : ∀ x, g x * shear I u hu = shear I u hu * g x
  all_cuts : ∀ (F : Cuts I) (J : Type) [Fintype J] (x : L), x ≠ 0 →
    (fun v => g x ∘ v) '' hat (frameCut F J u hu) = hat (frameCut F J u hu)

variable {I u hu} {K L : Type} [Field K] [Field L] {g : L →+* AddMonoid.End W}
  (G : Realization I u hu g)

include G in
theorem Realization.center (x : L) (z : W → W) (hz : Central H z) (v : W) :
    g x (z v) = z (g x v) :=
  full_center (G.arithmetic x) z hz v

include G in
theorem Realization.setwise {J : Type} [Fintype J] {P : Set (J → W)}
    (hp : (observed I u hu).has P) (x : L) (hx : x ≠ 0) : (fun v => g x ∘ v) '' P = P :=
  fixed g G.preserves hp x hx

include G in
theorem Realization.selectors (x : L) (e : Selector I) (v : W) :
    g x (Gaussian.frame u hu e v) = Gaussian.frame u hu e (g x v) := by
  let a : Bool → W := fun b => if b then Gaussian.frame u hu e v else v
  have h := G.preserves x (has_frame u hu (codes I) e) a rfl
  exact Eq.symm h

variable [Algebra K L] {f : K →+* AddMonoid.End W} {p : Branch ↪ Branch}

theorem Lift.realizes (A : Lift f g p)
    (base : ∀ x, f x ∈ ring I u hu)
    (raw : ∀ (F : Cuts I) (J : Type) [Fintype J] (x : K),
      ∀ v ∈ hat (frameCut F J u hu), f x ∘ v ∈ hat (frameCut F J u hu)) :
    Realization I u hu g := by
  have d := A.admitted (observed_in I u hu) base (at_observation I u hu)
  refine ⟨A.faithful,fun x => (d x).1,fun x => (d x).2.1,fun x => (d x).2.2,?_⟩
  intro F J _ x hx
  exact A.on_predicate ⟨frameCut F J u hu,rfl⟩ (raw F J)
    (fun a k i j => at_cut I u hu (code (p a) k i j) F J) x hx

theorem Lift.of_realization (A : Lift f g p) (B : Realization I u hu f) :
    Realization I u hu g := by
  apply A.realizes (fun x => ⟨B.arithmetic x,B.preserves x,B.shear_commute x⟩)
  intro F J _ x v hv
  by_cases h : x = 0
  · rw [h,_root_.map_zero]
    exact (ambient (model I u hu)).zero ⟨frameCut F J u hu,rfl⟩
  exact (B.all_cuts F J x h).subset ⟨v,hv,rfl⟩

theorem prolong (B : Realization I u hu f) (hs : Ready I u hu f p)
    (hi : ∀ x : L, IsIntegral K x) :
    ∃ g : L →+* AddMonoid.End W, Lift f g p ∧ Realization I u hu g := by
  obtain ⟨g,h⟩ := obtain_lift hs hi
  exact ⟨g,h,h.of_realization B⟩

#print axioms at_cut
#print axioms at_observation
#print axioms operation_mem
#print axioms Realization.center
#print axioms Realization.setwise
#print axioms Realization.selectors
#print axioms Lift.realizes
#print axioms Lift.of_realization
#print axioms prolong

end Graviterra.MatrixSlots
