import TetraStereo.Combinatorics.ShortExactTrioSums

/-!
# Simultaneous descent with two base coordinates

Three sets may overlap arbitrarily. Each needs two independent
residual readings, and their union as a family must cover the
supports of all silent mixed lists. The directions on distinct
sets can be unrelated. All three sets use one projection.
-/
namespace Zakharov.Transport.Trio
open Specialize.Triple Finset EmptySimplexPacking
variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

def projected (B : ι → Fin 2 → ZMod p) (X : ι → E K)
    (U : Fin 3 → E K) (φ : K →ₗ[ZMod p] ZMod p) (i : ι) : Fin 5 → ZMod p :=
  Fin.append (B i) (fun j => φ (test (U j) (X i)))

def Strong (B : ι → Fin 2 → ZMod p) (X : ι → E K) (S : Finset ι) :=
  ∃ x y, Indep x y ∧ On B X S x ∧ On B X S y

def Handles (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (U : Fin 3 → E K) (V : E K → Prop) :=
  (∃ x y, Adapted p U x y ∧ Reads p V x ∧ Reads p V y) ∨
  (∃ t : K, t ≠ 0 ∧ ∀ φ : K →ₗ[ZMod p] ZMod p, φ t ≠ 0 →
    ∀ v, V v → ¬ ∀ j, φ (test (U j) v) = 0)

variable {B : ι → Fin 2 → ZMod p} {X : ι → E K} [Finite K] [DecidableEq ι] [Fintype ι]

theorem descend (hp : 3 * 2 ^ Fintype.card ι < p) (h : Readout p (point B X))
    {U : Fin 3 → E K} (hu : ∀ S, Handles p U (Sums B X S)) :
    ∃ φ : K →ₗ[ZMod p] ZMod p, Hollow p (projected B X U φ) := by
  classical
  have per (S) : ∃ t : K, ∃ z w : Fin 2 → K, t ≠ 0 ∧ wedge z w ≠ 0 ∧
      ∀ φ : K →ₗ[ZMod p] ZMod p, φ t ≠ 0 → wedge (φ ∘ z) (φ ∘ w) ≠ 0 →
        ∀ v, Sums B X S v → ¬ ∀ j, φ (test (U j) v) = 0 := by
    rcases hu S with ⟨x,y,a,hx,hy⟩|⟨t,nt,ht⟩
    · exact guard (seen h S) hx hy a
    · exact ⟨t,![1,0],![0,1],nt,by simp [wedge],fun φ nz _ => ht φ nz⟩
  choose a z w na det keep using per
  let s := univ.image a
  let D := univ.image (fun S => (z S,w S))
  have sa : s.card ≤ 2 ^ Fintype.card ι := card_image_le.trans (by simp)
  have da : D.card ≤ 2 ^ Fintype.card ι := card_image_le.trans (by simp)
  obtain ⟨φ,good,minor⟩ := avoid_minors (p:=p) s D (by omega)
    (by rintro _ hb; obtain ⟨S,_,rfl⟩ := mem_image.mp hb; exact na S)
    (by rintro _ hb; obtain ⟨S,_,rfl⟩ := mem_image.mp hb; exact det S)
  refine ⟨φ,fun f hz i j => ?_⟩
  by_contra ne
  let S := univ.image f
  have silent : Silent B f := by
    intro l
    simpa [projected,sum_apply] using congrFun hz (Fin.castAdd 3 l)
  apply keep S φ (good _ (mem_image_of_mem _ (mem_univ S)))
    (minor _ (mem_image_of_mem _ (mem_univ S))) _ ⟨f,rfl,silent,⟨i,j,ne⟩,rfl⟩
  intro l
  rw [← test_sum,map_sum]
  simpa [projected,sum_apply] using congrFun hz (Fin.natAdd 2 l)

theorem three_sets (hp : 3 * 2 ^ Fintype.card ι < p) (h : Readout p (point B X))
    (T : Fin 3 → Finset ι) (strong : ∀ i, Strong B X (T i))
    (cover : ∀ f, Silent B f → (∃ i j, f i ≠ f j) → ∃ k, ∀ i, f i ∈ T k) :
    ∃ U φ, Hollow p (projected B X U φ) := by
  choose x y hi hx hy using strong
  obtain ⟨U,hu⟩ := align p x y hi
  refine ⟨U,descend hp h (fun S => ?_)⟩
  by_cases hv : ∃ v, Sums B X S v
  · obtain ⟨_,f,rfl,hs,mix,_⟩ := hv
    obtain ⟨k,hk⟩ := cover f hs mix
    have sub : univ.image f ⊆ T k := image_subset_iff.mpr fun i _ => hk i
    exact .inl ⟨_,_,hu k,(hx k).reads sub,(hy k).reads sub⟩
  · exact .inr ⟨1,one_ne_zero,fun _ _ v h => (hv ⟨v,h⟩).elim⟩

assert_kernel_only descend
assert_kernel_only three_sets
#print axioms Zakharov.Transport.Trio.three_sets
end Zakharov.Transport.Trio
