import TetraStereo.Combinatorics.GeoClassPatches
import Mathlib.Data.Matrix.Block

/-!
# Arbitrary redundant frames and rectangular row-space equality

Two lists of vectors with the same span are equivalent by an invertible
change of rows after padding with zeros. This works over arbitrary fields
and allows the number of relations and generators to differ by patch.
-/
namespace Zakharov.Specialize
open Finset Matrix
open scoped Classical

variable {ι η κ τ γ K : Type} [Fintype η] [Fintype κ] [Fintype τ]

def Spans [Semiring K] (I : ι → Prop) (R : κ → ι → K) (U : τ → ι → K) :=
  ∀ t, ∃ a : κ → K, ∀ i, I i → U t i = ∑ k, a k * R k i

def SameSpan [Semiring K] (I : ι → Prop) (R : κ → ι → K) (U : τ → ι → K) :=
  Spans I R U ∧ Spans I U R

variable [Field K]

private noncomputable def change (P : Matrix κ τ K) (Q : Matrix τ κ K) :
    Matrix (κ ⊕ τ) (κ ⊕ τ) K :=
  fromBlocks 1 (-P) 0 1 * fromBlocks 1 0 Q 1

private theorem change_det (P : Matrix κ τ K) (Q : Matrix τ κ K) :
    (change P Q).det ≠ 0 := by
  have hh : change P Q * (fromBlocks 1 0 (-Q) 1 * fromBlocks 1 P 0 1) = 1 := by
    unfold change
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (fromBlocks 1 0 Q 1)]
    simp [fromBlocks_multiply,fromBlocks_one]
  have h := congrArg Matrix.det hh
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,zero_mul] at h
  exact zero_ne_one h

private theorem transform (P : Matrix κ τ K) (Q : Matrix τ κ K)
    (r : κ → K) (s : τ → K) (h : P *ᵥ s = r) (e : Q *ᵥ r = s) :
    change P Q *ᵥ Sum.elim r 0 = Sum.elim (0 : κ → K) s := by
  have rep {L M : Type} (a : L → K) (b : M → K) :
      Sum.elim a b ∘ Sum.inl = a ∧ Sum.elim a b ∘ Sum.inr = b := ⟨rfl,rfl⟩
  unfold change
  rw [← mulVec_mulVec]
  simp only [fromBlocks_mulVec,(rep _ _).1,(rep _ _).2,one_mulVec,zero_mulVec,
    add_zero,e,neg_mulVec,h,add_neg_cancel,zero_add]

theorem padded {I : ι → Prop} {R : κ → ι → K} {U : τ → ι → K}
    (h : SameSpan I R U) :
    ∃ A : Matrix (κ ⊕ τ) (κ ⊕ τ) K, A.det ≠ 0 ∧
      ∀ i, I i → A *ᵥ Sum.elim (fun k => R k i) 0 = Sum.elim (0 : κ → K) (fun t => U t i) := by
  choose Q hQ using h.1
  choose P hP using h.2
  exact ⟨change (.of P) (.of Q),change_det _ _,fun i hi =>
    transform _ _ _ _ (funext fun k => (hP k i hi).symm)
      (funext fun t => (hQ t i hi).symm)⟩

structure Rectangle (ι η κ τ γ : Type) where
  region : γ → ι → Prop
  N : γ → τ → η → ℤ
  B : γ → τ → ι → ℤ
  R : γ → κ → ι → ℤ

namespace Rectangle
variable (P : Rectangle ι η κ τ γ)

def pad : Plan ι η (κ ⊕ τ) γ where
  region := P.region
  N g := Sum.elim 0 (P.N g)
  B g := Sum.elim 0 (P.B g)
  R g := Sum.elim (P.R g) 0

def Works (p : ℕ) :=
  ∃ x : η → ι → ZMod p, ∀ g, SameSpan (P.region g) (fun k i => (P.R g k i : ZMod p))
    (fun t i => (P.B g t i : ZMod p) + ∑ j, (P.N g t j : ZMod p) * x j i)

theorem modular {p : ℕ} [Fact p.Prime] (h : P.Works p) : P.pad.Modular p := by
  obtain ⟨x,hx⟩ := h
  choose A hA e using fun g => padded (hx g)
  refine ⟨x,A,?_,?_⟩
  · intro g
    convert hA g using 2
  intro g a i hi
  have he := congrFun (e g i hi).symm a
  have eq : (fun k => (P.pad.R g k i : ZMod p)) =
      Sum.elim (fun k => (P.R g k i : ZMod p)) (0 : τ → ZMod p) := by
    funext k
    cases k <;> simp [pad]
  rw [← eq] at he
  cases a <;> simpa [pad,mulVec,dotProduct] using he

end Rectangle

assert_kernel_only padded
assert_kernel_only Rectangle.modular
end Zakharov.Specialize

namespace Zakharov.Family
open Finset Specialize Filter
open scoped Classical
variable {κ τ γ σ : Type} [Fintype κ] [Fintype τ] [Fintype γ] {d e n : ℕ}

theorem rectangle (f : Family (d+e) n) (b : Configuration (Fin n) d)
    (P : Rectangle (Fin n) (Fin e) κ τ γ)
    (base : ∀ g a, Generated b (P.region g) (P.B g a))
    (cover : ∀ w : Comparison (Fin n), (∀ j, w.agrees (fun i => b i j)) →
      ∃ g : γ, w.On (P.region g) ∧
        ∀ r, f.data w.imageSupport r → Span (P.R g) w.imageSupport r)
    (modular : ∀ᶠ j in (u : Filter ℕ), P.Works (f.p j)) :
    ∃ x : Fin e → Fin n → ℤ, UnitConfig (joinRows b x) := by
  apply f.patches b P.pad
  · intro g a
    cases a with
    | inl k => exact ⟨1,0,by decide,fun _=>0,fun i _ => by simp [Rectangle.pad]⟩
    | inr t => exact base g t
  · intro w h
    obtain ⟨g,hw,hh⟩ := cover w h
    refine ⟨g,hw,fun r hr => ?_⟩
    obtain ⟨c,hc,a,ha⟩ := hh r hr
    refine ⟨c,hc,Sum.elim a 0,?_⟩
    intro i hi
    simpa [Rectangle.pad,Fintype.sum_sum_type] using ha i hi
  · apply modular.mono
    intro j hj
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    exact P.modular hj

theorem finiteMenu [Finite σ] (f : Family (d+e) n) (b : Configuration (Fin n) d)
    (P : σ → Rectangle (Fin n) (Fin e) κ τ γ)
    (base : ∀ s g a, Generated b ((P s).region g) ((P s).B g a))
    (cover : ∀ s, ∀ w : Comparison (Fin n), (∀ j, w.agrees (fun i => b i j)) →
      ∃ g : γ, w.On ((P s).region g) ∧
        ∀ r, f.data w.imageSupport r → Span ((P s).R g) w.imageSupport r)
    (modular : ∀ᶠ j in (u : Filter ℕ), ∃ s, (P s).Works (f.p j)) :
    ∃ x : Fin e → Fin n → ℤ, UnitConfig (joinRows b x) := by
  obtain ⟨s,hs⟩ := Ultrafilter.eventually_exists_iff.mp modular
  exact f.rectangle b (P s) (base s) (cover s) hs

assert_kernel_only rectangle
assert_kernel_only finiteMenu
end Zakharov.Family
