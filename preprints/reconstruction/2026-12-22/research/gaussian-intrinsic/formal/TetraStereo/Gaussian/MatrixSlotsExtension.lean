import TetraStereo.Gaussian.MatrixSlotsReserve
import TetraStereo.Gaussian.MatrixSlotsStable
import TetraStereo.Gaussian.MatrixSlotsSymmetry

/-!
# Graviterra — simultaneous inheritance under a field extension

An extension obtained using the left branch systems retains every
subring constraint verified on these systems and the base field.
In particular it preserves every common invariant arithmetic label.
The entire right family continues to commute with it.
-/

noncomputable section
namespace Graviterra.MatrixSlots
open Hat Shear ScalarTable ScalarTerms

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop}

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {f : K →+* AddMonoid.End (Hat.Space (gaussian I u hu))} {g : L →+* AddMonoid.End (Hat.Space (gaussian I u hu))}
  {p : Branch ↪ Branch}

structure Lift (f : K →+* AddMonoid.End (Hat.Space (gaussian I u hu))) (g : L →+* AddMonoid.End (Hat.Space (gaussian I u hu)))
    (p : Branch ↪ Branch) : Prop where
  faithful : Function.Injective g
  extends_base : ∀ x, g (algebraMap K L x) = f x
  finite : ∀ x, g x ∈ generated I u hu f ((side false).trans p)
  spare : Ready I u hu g ((side true).trans p)

theorem obtain_lift (hs : Ready I u hu f p) (hi : ∀ x : L, IsIntegral K x) :
    ∃ g : L →+* AddMonoid.End (Hat.Space (gaussian I u hu)), Lift f g p := by
  obtain ⟨g,i,e,m,r⟩ := reserve I u hu f p hs L hi
  exact ⟨g,i,e,m,r⟩

variable (G : Lift f g p)
include G

theorem Lift.into (P : Subring (AddMonoid.End (Hat.Space (gaussian I u hu))))
    (base : ∀ x, f x ∈ P) (inside : ∀ a k i j, entry I u hu (p a) k i j ∈ P) (x : L) :
    g x ∈ P :=
  generated_le I u hu f ((side false).trans p) P base (fun a => inside (side false a))
    (G.finite x)

theorem Lift.on_predicate {J : Type} [Fintype J] {P : Set (J → Hat.Space (gaussian I u hu))}
    (hp : (ambient (gaussian I u hu)).alg.has P)
    (base : ∀ x, ∀ v ∈ P, f x ∘ v ∈ P)
    (inside : ∀ a k i j, ∀ v ∈ P, entry I u hu (p a) k i j ∘ v ∈ P)
    (x : L) (hx : x ≠ 0) : (fun v => g x ∘ v) '' P = P :=
  stable_fixed g hp (G.into (stable hp) base inside) x hx

theorem Lift.admitted {D : ScalarTerms.Old (Hat.Space (gaussian I u hu))}
    (inc : InAmbient (ambient (gaussian I u hu)) D)
    (base : ∀ x, f x ∈ admissible inc (shear I u hu))
    (keep : ∀ m, Preserves D (operation I u hu m)) (x : L) :
    Arithmetic (g x) ∧ Preserves D (g x) ∧ g x * shear I u hu = shear I u hu * g x :=
  G.into (admissible inc (shear I u hu)) base (fun a k i j =>
    ⟨operation_graph I u hu (code (p a) k i j),keep _,operation_shear I u hu _⟩) x

#print axioms obtain_lift
#print axioms Lift.into
#print axioms Lift.on_predicate
#print axioms Lift.admitted

end Graviterra.MatrixSlots
