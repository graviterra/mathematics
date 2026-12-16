import TetraStereo.Combinatorics.GeoClassFull
import TetraStereo.Combinatorics.GeoClassThree
import TetraStereo.Combinatorics.WideSecond

/-!
# Two independent gains give a fixed full frame on every child

On such a patch, any two ambient heights supplementing the base already
span the two bounded directions there. Conversely the bounded directions
recover both heights, including on every smaller support.
-/
namespace Zakharov.Family
open Filter Finset Specialize Specialize.Triple
open scoped Classical
variable {d n : ℕ} {b : Fin d → Row (Fin n)} {f : Family (d+2) n}

def HeightPair (f : Family (d+2) n) (b : Fin d → Row (Fin n)) (j : ℕ)
    (Y Z : Fin n → ZMod (f.p j)) :=
  ∀ I, ∀ r : Row (Fin n),
    (∃ (c : ZMod (f.p j)) (a : Fin (d+2) → ZMod (f.p j)),
      ∀ i, I i → (r i : ZMod (f.p j)) = c + ∑ k, a k * f.X j i k) →
    Mix (layers b) I Y Z (fun i => (r i : ZMod (f.p j)))

theorem TwoGain.complete {I J : Support (Fin n)} (h : f.TwoGain b J)
    (sub : ∀ i, I i → J i) (ambient : ∀ᶠ j in (u : Filter ℕ), ∃ Y Z, f.HeightPair b j Y Z) :
    ∃ T U : Row (Fin n),
      (∀ r, f.data I r → Span (extra (extra (layers b) T) U) I r) ∧
      (∀ᶠ j in (u : Filter ℕ), ∀ Y Z, f.HeightPair b j Y Z →
        SameSpan I (fun k i => (extra (extra (layers b) T) U k i : ZMod (f.p j)))
          (Sum.elim (fun k i => (layers b k i : ZMod (f.p j)))
            (![Y,Z] : Fin 2 → Fin n → ZMod (f.p j)))) := by
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => lt_of_lt_of_le hj (f.grows j)
  obtain ⟨T,U,ht,hu,nt,nu⟩ := h
  have nT : ∀ᶠ j in (u : Filter ℕ), ¬ ModSpan (f.p j) (layers b) J T :=
    Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u f.p f.prime big).mpr nt)
  have mu : ∀ᶠ j in (u : Filter ℕ), ¬ ModSpan (f.p j) (extra (layers b) T) J U :=
    Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u f.p f.prime big).mpr nu)
  have he := ((f.affine _ _).mp ht).and (((f.affine _ _).mp hu).and (nT.and mu))
  refine ⟨T,U,?_,?_⟩
  · intro r hr
    apply (span_iff _ _ _ u f.p f.prime big).mpr
    refine (he.and (ambient.and ((f.affine I r).mp hr))).mono ?_
    rintro j ⟨⟨hT,hU,gt,gu⟩,⟨Y,Z,rep⟩,hr⟩
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    obtain ⟨a,c,w,hw⟩ := rep I r hr
    have q : Mix (layers b) J Y Z (fun i => a*Y i+c*Z i+∑ k, w k * layers b k i) :=
      ⟨a,c,w,fun _ _ => rfl⟩
    obtain ⟨e,g,l,hl⟩ := (rep J T hT).change (rep J U hU) gt gu q
    apply Mix.modular
    exact ⟨e,g,l,fun i hi => (hw i hi).trans (hl i (sub i hi))⟩
  · refine he.mono ?_
    rintro j ⟨hT,hU,gt,gu⟩ Y Z rep
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    have h := (rep J T hT).equiv (rep J U hU) gt gu
    constructor
    · intro t
      obtain ⟨a,ha⟩ := h.1 t
      exact ⟨a,fun i hi => ha i (sub i hi)⟩
    · intro k
      obtain ⟨a,ha⟩ := h.2 k
      exact ⟨a,fun i hi => ha i (sub i hi)⟩

assert_kernel_only TwoGain.complete
end Zakharov.Family
