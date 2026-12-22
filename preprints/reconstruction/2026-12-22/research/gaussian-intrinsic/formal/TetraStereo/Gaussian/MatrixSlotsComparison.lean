import TetraStereo.Gaussian.ScalarArithmetic

/-!
# Graviterra — injectivity modulo a label from two projections

On a common domain, a map with a larger image has a smaller kernel.
If the map carries the kernel of the other projection modulo Q into
Q, the two preimages of Q coincide, provided Q lies in both images.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Compare
open Function Set ScalarMeets ScalarTable ScalarTerms ScalarWitness

variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype I] [Fintype J] {P : Set (I → V)} {Q : Set (J → V)}
  {f g : (I → V) → (J → V)}

lemma pre (hf : H.alg.has (plot f)) (hq : H.alg.has Q) : H.alg.has (f ⁻¹' Q) := by
  have e : f ⁻¹' Q = left (plot f ∩ {z | z ∘ Sum.inr ∈ Q}) := by
    ext x
    constructor
    · exact fun hx => ⟨Sum.elim x (f x),⟨rfl,hx⟩,rfl⟩
    rintro ⟨z,⟨hz,hq'⟩,rfl⟩
    exact Eq.mp (congrArg (· ∈ Q) hz) hq'
  rw [e]
  exact left_has (H.alg.cap hf (H.alg.pull Sum.inr hq))

lemma null (T : Ranks H) (hp : H.alg.has P) (hq : H.alg.has Q)
    (hf : H.alg.has (plot f)) (cover : Q ⊆ f '' P) :
    S.G.d (P ∩ f ⁻¹' Q) = S.G.d Q + S.G.d (part f P) := by
  have a : f '' (P ∩ f ⁻¹' Q) = Q := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ h => h.2) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := cover hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have b : part f (P ∩ f ⁻¹' Q) = part f P := by
    refine Subset.antisymm (fun _ h => ⟨h.1.1,h.2⟩) ?_
    rintro x ⟨hx,h⟩
    exact ⟨⟨hx,show f x ∈ Q from h.symm ▸ H.zero hq⟩,h⟩
  rw [nullity T hf (H.alg.cap hp (pre hf hq)),a,b]

theorem equal (T : Ranks H) (hp : H.alg.has P) (hq : H.alg.has Q)
    (hf : H.alg.has (plot f)) (hg : H.alg.has (plot g))
    (cover : Q ⊆ f '' P) (big : f '' P ⊆ g '' P)
    (small : ∀ x ∈ P, f x ∈ Q → g x ∈ Q) :
    ∀ x ∈ P, g x ∈ Q → f x ∈ Q := by
  have eq : P ∩ f ⁻¹' Q = P ∩ g ⁻¹' Q := by
    by_contra ne
    have a := T.strict (H.alg.cap hp (pre hf hq)) (H.alg.cap hp (pre hg hq))
      (fun x h => ⟨h.1,small x h.1 h.2⟩) ne
    rw [null T hp hq hf cover,null T hp hq hg (cover.trans big)] at a
    have b := mono T (image_has hf hp) (image_has hg hp) big
    linarith only [a,b,nullity T hf hp,nullity T hg hp]
  exact fun x hx h => (show x ∈ P ∩ f ⁻¹' Q from eq.symm ▸
    (show x ∈ P ∩ g ⁻¹' Q from ⟨hx,h⟩)).2

#print axioms pre
#print axioms null
#print axioms equal

end Graviterra.MatrixSlots.Compare
