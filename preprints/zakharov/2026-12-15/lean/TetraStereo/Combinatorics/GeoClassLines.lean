import TetraStereo.Combinatorics.GeoClassRect

/-!
# Simultaneous gluing through three lines of height combinations

A family of proper linear subspaces can vary with the prime. In two
dimensions, choose two representative lines as a basis, adding arbitrary
lines to complete a basis when necessary. A possible third direction is
a y + b z. The two coefficients need not be fixed over the primes.
Rescaling y and z reduces all the rows to finitely many possibilities.

The proof allows any number of heights and one extra direction, including
zero coefficients. Each patch can use any subset of the indicated lines,
including all coordinates on full patches.
-/

namespace Zakharov.Specialize
open Finset
open scoped Classical
variable {ι η κ τ β γ K : Type} [Fintype κ] [Fintype τ] [Fintype η]

theorem SameSpan.rescale [Field K] {I : ι → Prop} {R : κ → ι → K} {U V : τ → ι → K}
    (h : SameSpan I R U)
    (m : ∀ t, ∃ a : K, a ≠ 0 ∧ ∀ i, I i → V t i = a * U t i) : SameSpan I R V := by
  choose a ha e using m
  constructor
  · intro t
    obtain ⟨b,hb⟩ := h.1 t
    refine ⟨fun j => a t * b j,fun i hi => ?_⟩
    simp only [e t i hi,hb i hi,mul_assoc,mul_sum]
  · intro k
    obtain ⟨b,hb⟩ := h.2 k
    refine ⟨fun t => b t / a t,fun i hi => ?_⟩
    rw [hb i hi]
    apply sum_congr rfl
    intro t _
    rw [e t i hi,← mul_assoc,div_mul_cancel₀ _ (ha t)]

def OnLines [CommRing K] (I : ι → Prop) (y : η → ι → K) (a : η → K) (v : ι → K) :=
  (∃ k c, ∀ i, I i → v i = c * y k i) ∨
  (∃ c, ∀ i, I i → v i = c * ∑ k, a k * y k i)

private noncomputable def unitPart [Field K] (x : K) : K := if x = 0 then 1 else x

private theorem unitPart_ne [Field K] (x : K) : unitPart x ≠ 0 := by
  unfold unitPart
  split <;> simp_all

theorem OnLines.normalize [Field K] {I : ι → Prop} {y : η → ι → K} {a : η → K}
    {v : ι → K} (h : OnLines I y a v) :
    ∃ χ : η → Bool, ∃ c : K, c ≠ 0 ∧ ∀ i, I i →
      (∑ k, (if χ k then (1:K) else 0) * (unitPart (a k) * y k i)) = c * v i := by
  rcases h with ⟨k,c,hc⟩|⟨c,hc⟩
  · by_cases hz : c = 0
    · exact ⟨fun _ => false,1,one_ne_zero,fun i hi => by simp [hc i hi,hz]⟩
    refine ⟨fun j => decide (j = k),unitPart (a k) / c,div_ne_zero (unitPart_ne _) hz,?_⟩
    intro i hi
    rw [hc i hi,← mul_assoc,div_mul_cancel₀ _ hz]
    simp
  · by_cases hz : c = 0
    · exact ⟨fun _ => false,1,one_ne_zero,fun i hi => by simp [hc i hi,hz]⟩
    refine ⟨fun j => decide (a j ≠ 0),c⁻¹,inv_ne_zero hz,?_⟩
    intro i hi
    rw [hc i hi,inv_mul_cancel_left₀ hz]
    apply sum_congr rfl
    intro k _
    by_cases hk : a k = 0 <;> simp [hk,unitPart]

structure Directions (ι κ β γ : Type) where
  region : γ → ι → Prop
  B : γ → β → ι → ℤ
  R : γ → κ → ι → ℤ

namespace Directions
variable (P : Directions ι κ β γ) [Fintype β]

def incidence (χ : γ → τ → η → Bool) : Rectangle ι η κ (β ⊕ τ) γ where
  region := P.region
  R := P.R
  N g := Sum.elim 0 (fun t j => if χ g t j then 1 else 0)
  B g := Sum.elim (P.B g) 0

def Charts (η τ : Type) [Fintype η] [Fintype τ] (p : ℕ) :=
  ∃ (y : η → ι → ZMod p) (a : η → ZMod p) (V : γ → τ → ι → ZMod p),
    (∀ g t, OnLines (P.region g) y a (V g t)) ∧
    ∀ g, SameSpan (P.region g) (fun k i => (P.R g k i : ZMod p))
      (Sum.elim (fun b i => (P.B g b i : ZMod p)) (V g))

theorem works {p : ℕ} [Fact p.Prime] (h : P.Charts η τ p) :
    ∃ χ : γ → τ → η → Bool, (P.incidence χ).Works p := by
  obtain ⟨y,a,V,hV,hh⟩ := h
  choose χ c hc e using fun g t => (hV g t).normalize
  refine ⟨χ,fun j i => unitPart (a j)*y j i,fun g => (hh g).rescale ?_⟩
  intro t
  cases t with
  | inl b => exact ⟨1,one_ne_zero,fun i _ => by simp [incidence]⟩
  | inr t =>
    refine ⟨c g t,hc g t,fun i hi => ?_⟩
    simpa [incidence,apply_ite (Int.cast (R := ZMod p))] using e g t i hi

end Directions

assert_kernel_only Directions.works

end Zakharov.Specialize

namespace Zakharov.Family
open Specialize Filter
open scoped Classical
variable {κ β γ : Type} [Fintype κ] [Fintype β] [Fintype γ] {d e n : ℕ}

/-- The two-height case allows three prime-dependent directions. In e
heights one may use e coordinate directions and one arbitrary extra line. -/
theorem threeLines (f : Family (d+e) n) (b : Configuration (Fin n) d)
    (P : Directions (Fin n) κ β γ) (τ : Type) [Fintype τ]
    (base : ∀ g j, Generated b (P.region g) (P.B g j))
    (cover : ∀ w : Comparison (Fin n), (∀ j, w.agrees (fun i => b i j)) →
      ∃ g : γ, w.On (P.region g) ∧
        ∀ r, f.data w.imageSupport r → Span (P.R g) w.imageSupport r)
    (modular : ∀ᶠ j in (u : Filter ℕ), P.Charts (Fin e) τ (f.p j)) :
    ∃ x : Fin e → Fin n → ℤ, UnitConfig (joinRows b x) := by
  apply f.finiteMenu b (fun χ : γ → τ → Fin e → Bool => P.incidence χ)
  · intro χ g t
    cases t with
    | inl k => exact base g k
    | inr t => exact ⟨1,0,by decide,fun _=>0,fun i _ => by simp [Directions.incidence]⟩
  · exact fun _ => cover
  · apply modular.mono
    intro j hj
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    exact P.works hj

assert_kernel_only threeLines
end Zakharov.Family
