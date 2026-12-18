import TetraStereo.Combinatorics.GeoClassFull

/-! # Specialization with an intermediate row test -/
namespace Zakharov.Specialize
open Finset Filter
open scoped Classical
variable {γ ι β κ : Type} [Fintype β] [Fintype κ] {p : ℕ}

abbrev Mark := Fin 3 × Fin 3 × Bool

def coeff (m : Mark) (k : Fin 3) : ℤ :=
  (if k = m.1 then 1 else 0) - (if m.2.2 then (if k = m.2.1 then 1 else 0) else 0)

def Allowed (y : Fin 3 → ι → ZMod p) (v : ι → ZMod p) :=
  ∃ m : Mark, ∃ a : ZMod p, a ≠ 0 ∧ ∀ i, (∑ k, (coeff m k : ZMod p) * y k i) = a * v i

theorem Allowed.zero [Fact p.Prime] (y : Fin 3 → ι → ZMod p) : Allowed y 0 :=
  ⟨(0,0,true),1,one_ne_zero,fun i => by simp [coeff]⟩

theorem Allowed.axis [Fact p.Prime] (y : Fin 3 → ι → ZMod p) (j : Fin 3) :
    Allowed y (y j) :=
  ⟨(j,j,false),1,one_ne_zero,fun i => by simp [coeff]⟩

def encoding (P : Directions ι κ β γ) (χ : γ → Fin 3 → Mark) :
    Rectangle ι (Fin 3) κ (β ⊕ Fin 3) γ where
  region := P.region
  R := P.R
  N g := Sum.elim 0 (fun t => coeff (χ g t))
  B g := Sum.elim (P.B g) 0

def Encoded (P : Directions ι κ β γ) (p : ℕ) :=
  ∃ (y : Fin 3 → ι → ZMod p) (V : γ → Fin 3 → ι → ZMod p),
    (∀ g t, Allowed y (V g t)) ∧
    ∀ g, SameSpan (P.region g) (fun k i => (P.R g k i : ZMod p))
      (Sum.elim (fun b i => (P.B g b i : ZMod p)) (V g))

theorem Encoded.works [Fact p.Prime] {P : Directions ι κ β γ} (h : Encoded P p) :
    ∃ χ, (encoding P χ).Works p := by
  obtain ⟨y,V,hV,hh⟩ := h
  choose χ c hc e using hV
  refine ⟨χ,y,fun g => (hh g).rescale ?_⟩
  intro t
  cases t with
  | inl b => exact ⟨1,one_ne_zero,fun i _ => by simp [encoding]⟩
  | inr t =>
    refine ⟨c g t,hc g t,fun i _ => ?_⟩
    simpa [encoding] using e g t i

end Zakharov.Specialize

namespace Zakharov.Family
open Finset Specialize Filter
open scoped Classical
variable {κ γ : Type} [Fintype κ] [Fintype γ] {d n : ℕ}

theorem recover_rows (f : Family (d+3) n) (b : Fin d → Row (Fin n))
    (P : Directions (Fin n) κ (Option (Fin d)) γ)
    (base : ∀ g t, P.B g t = layers b t)
    (stop : ∀ w : Comparison (Fin n), (∀ k, w.agrees (b k)) →
      (∀ g, w.On (P.region g) → ∀ t, w.agrees (P.R g t)) → False)
    (h : ∀ᶠ j in (u : Filter ℕ), Encoded P (f.p j)) : n ≤ L (d+3) := by
  have all : ∀ᶠ j in (u : Filter ℕ), ∃ χ, (encoding P χ).pad.Modular (f.p j) := by
    refine h.mono ?_
    intro j hj
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    obtain ⟨χ,e⟩ := hj.works
    exact ⟨χ,(encoding P χ).modular e⟩
  obtain ⟨χ,hχ⟩ := Ultrafilter.eventually_exists_iff.mp all
  let D := (encoding P χ).pad
  have many (M : ℕ) : ∃ p, M < p ∧ Nat.Prime p ∧ D.Modular p := by
    have large : ∀ᶠ j in (u : Filter ℕ), M < j :=
      (eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)
    obtain ⟨j,hj,h'⟩ := (large.and hχ).exists
    exact ⟨f.p j,hj.trans_le (f.grows j),f.prime j,h'⟩
  obtain ⟨_,x,_,hs⟩ := D.specialize many
  have hu : UnitConfig (joinRows (fun i j => b j i) x) := by
    intro w he
    have hb (j : Fin d) : w.agrees (b j) := by
      simpa only [joinRows,Equiv.symm_apply_apply,Sum.elim_inl] using he (finSumFinEquiv (.inl j))
    have hx (k : Fin 3) : w.agrees (x k) := by
      simpa only [joinRows,Equiv.symm_apply_apply,Sum.elim_inr] using he (finSumFinEquiv (.inr k))
    refine stop w hb (fun g hw t => ?_)
    have hag : ∀ a, w.agrees (D.B g a) := by
      intro a
      cases a with
      | inl _ => exact w.constant 0
      | inr a =>
        cases a with
        | inr _ => exact w.constant 0
        | inl a =>
          cases a with
          | none => simpa [D,encoding,Rectangle.pad,base,layers,extra] using w.constant 1
          | some k => simpa [D,encoding,Rectangle.pad,base,layers,extra] using hb k
    exact Plan.recovers hs g hw hag hx (.inl t)
  exact le_csSup (lBounded _) (show n ∈ lSizes (d+3) from ⟨_,hu⟩)

assert_kernel_only recover_rows
end Zakharov.Family
