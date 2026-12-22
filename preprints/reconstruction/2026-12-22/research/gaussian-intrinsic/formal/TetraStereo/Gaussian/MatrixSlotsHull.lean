import TetraStereo.Gaussian.MatrixSlotsComparison
import TetraStereo.Gaussian.HatTable
import TetraStereo.Gaussian.ScalarTransport

/-!
# Graviterra — the smallest invariant arithmetic label

Intersect every arithmetic label of the given arity containing a set
and stable under every arithmetic preserver of the old observations.
This construction is valid for arbitrary sets of tuples.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Fixed
open Hat Function Set ScalarTable ScalarTerms

variable {S : Hat.System} {I J : Type} [Fintype I] [Fintype J]
  {D : Old (Space S)} {P : Set (I → Space S)} {Q : Set (J → Space S)}
  {f : (I → Space S) → (J → Space S)}

structure Guard (D : Old (Space S)) (P : Set (I → Space S)) : Prop where
  arithmetic : (ambient S).alg.has P
  keep : ∀ Z : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph Z) →
    Preserves D Z → ∀ v ∈ P, Z ∘ v ∈ P

theorem old (inc : InAmbient (ambient S) D) (h : D.has P) : Guard D P :=
  ⟨inc h,fun _ _ hs => hs h⟩

def span (D : Old (Space S)) (P : Set (I → Space S)) : Set (I → Space S) :=
  {x | ∀ Y : Set (I → Space S), Guard D Y → P ⊆ Y → x ∈ Y}

omit [Fintype I] in
theorem into : P ⊆ span D P := fun _ hx _ _ h => h hx

omit [Fintype I] in
theorem minimal {Y : Set (I → Space S)} (h : Guard D Y) (le : P ⊆ Y) :
    span D P ⊆ Y := fun _ hx => hx Y h le

theorem guarded (D : Old (Space S)) (P : Set (I → Space S)) :
    Guard D (span D P) := by
  refine ⟨?_,?_⟩
  · let A := {Y : Set (I → Space S) // Guard D Y ∧ P ⊆ Y}
    have labels (a : A) : ∃ L : Label S I, hat L = a.val := a.property.1.arithmetic
    choose L hL using labels
    obtain ⟨T,hT,_⟩ := all_meets L
    refine ⟨T,hT.trans ?_⟩
    ext x
    constructor
    · intro h Y g s
      exact (hL ⟨Y,g,s⟩) ▸ h ⟨Y,g,s⟩
    intro h a
    rw [hL]
    exact h _ a.property.1 a.property.2
  intro Z hz hs v hv Y g sub
  exact g.keep Z hz hs v (hv Y g sub)

structure Map (D : Old (Space S)) (f : (I → Space S) → (J → Space S)) : Prop where
  arithmetic : (ambient S).alg.has (plot f)
  equivariant : ∀ Z : Space S →+ Space S, (ambient S).alg.has (ScalarTerms.graph Z) →
    Preserves D Z → ∀ v, f (Z ∘ v) = Z ∘ f v

theorem Map.image (m : Map D f) (h : Guard D P) : Guard D (f '' P) := by
  refine ⟨image_has m.arithmetic h.arithmetic,?_⟩
  rintro Z hz hs _ ⟨v,hv,rfl⟩
  exact ⟨_,h.keep Z hz hs v hv,m.equivariant Z hz hs v⟩

theorem Map.preimage (m : Map D f) (h : Guard D Q) : Guard D (f ⁻¹' Q) := by
  refine ⟨Compare.pre m.arithmetic h.arithmetic,?_⟩
  intro Z hz hs v hv
  change f (Z ∘ v) ∈ Q
  rw [m.equivariant Z hz hs]
  exact h.keep Z hz hs _ hv

theorem Guard.pull (h : Guard D P) (i : I → J) : Guard D {v : J → Space S | v ∘ i ∈ P} :=
  ⟨(ambient S).alg.pull i h.arithmetic,fun Z hz hs v hv => h.keep Z hz hs (v ∘ i) hv⟩

theorem Guard.cap {Q : Set (I → Space S)} (h : Guard D P) (k : Guard D Q) :
    Guard D (P ∩ Q) :=
  ⟨(ambient S).alg.cap h.arithmetic k.arithmetic,
    fun Z hz hs v hv => ⟨h.keep Z hz hs v hv.1,k.keep Z hz hs v hv.2⟩⟩

theorem Guard.all {Y : J → Set (I → Space S)} (h : ∀ j, Guard D (Y j)) :
    Guard D {v | ∀ j, v ∈ Y j} :=
  ⟨(ambient S).alg.all Y (fun j => (h j).arithmetic),
    fun Z hz hs v hv j => (h j).keep Z hz hs v (hv j)⟩

#print axioms guarded
#print axioms Map.image
#print axioms Map.preimage
#print axioms Guard.pull
#print axioms Guard.cap
#print axioms Guard.all

end Graviterra.MatrixSlots.Fixed
