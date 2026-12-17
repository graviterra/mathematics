import TetraStereo.Combinatorics.GeoClassLift

/-! # Rational span, modular span and patch specialization -/

namespace Zakharov.Specialize
open Finset Filter
open scoped Classical

variable {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ]

def extra (B : κ → ι → ℤ) (r : ι → ℤ) : Option κ → ι → ℤ
  | none => r
  | some k => B k

def Span (B : κ → ι → ℤ) (I : ι → Prop) (r : ι → ℤ) : Prop :=
  ∃ c : ℤ, c ≠ 0 ∧ ∃ a : κ → ℤ, ∀ i, I i → c*r i = ∑ k, a k * B k i

def ModSpan (p : ℕ) (B : κ → ι → ℤ) (I : ι → Prop) (r : ι → ℤ) : Prop :=
  ∃ a : κ → ZMod p, ∀ i, I i → (r i : ZMod p) = ∑ k, a k * (B k i : ZMod p)

variable {B : κ → ι → ℤ} {r t y : ι → ℤ} {I : ι → Prop}

omit [Fintype ι] in
theorem Span.extend (h : Span B I r) (y : ι → ℤ) : Span (Specialize.extra B y) I r := by
  obtain ⟨c,hc,a,h⟩ := h
  refine ⟨c,hc,fun k => k.elim 0 a,?_⟩
  intro i hi
  simpa [Fintype.sum_option,Specialize.extra] using h i hi

omit [Fintype ι] in
theorem Span.compose (h : Span (extra B t) I r) (ht : Span (extra B y) I t) :
    Span (extra B y) I r := by
  obtain ⟨c,hc,a,ha⟩ := h
  obtain ⟨d,hd,e,he⟩ := ht
  refine ⟨d*c,mul_ne_zero hd hc,fun k => k.elim (a none*e none)
      (fun j => a none*e (some j)+d*a (some j)), ?_⟩
  intro i hi
  have h₁ := ha i hi
  have h₂ := he i hi
  simp only [Fintype.sum_option,extra] at h₁ h₂ ⊢
  rw [mul_assoc,h₁,mul_add,mul_left_comm d (a none),h₂]
  simp only [Option.elim,add_mul,mul_assoc,sum_add_distrib,← mul_sum,mul_add]
  ring

theorem span_iff (B : κ → ι → ℤ) (I : ι → Prop) (r : ι → ℤ)
    {α : Type} (u : Ultrafilter α) (p : α → ℕ)
    (pr : ∀ j, (p j).Prime) (large : ∀ M, ∀ᶠ j in (u : Filter α), M < p j) :
    Span B I r ↔ ∀ᶠ j in (u : Filter α), ModSpan (p j) B I r := by
  constructor
  · rintro ⟨c,hc,a,h⟩
    apply (large c.natAbs).mono
    intro j hj
    letI : Fact (p j).Prime := ⟨pr j⟩
    have nz : (c : ZMod (p j)) ≠ 0 := by
      intro he
      have bad := Int.natAbs_le_of_dvd_ne_zero
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he) hc
      rw [Int.natAbs_natCast] at bad
      exact hj.not_ge bad
    refine ⟨fun k => (c : ZMod (p j))⁻¹ * a k, ?_⟩
    intro i hi
    have eq := congrArg (fun z : ℤ => (z : ZMod (p j))) (h i hi)
    simp only [Int.cast_mul,Int.cast_sum] at eq
    simp only [mul_assoc,← mul_sum,← eq,inv_mul_cancel_left₀ nz]
  · intro h
    let A (i : ι) (k : Option κ) := if I i then extra B (-r) k i else 0
    obtain ⟨j,hj,big⟩ := (h.and (large ((1 + ∑ i, ∑ k, (A i k).natAbs)^Fintype.card (Option κ)))).exists
    letI : Fact (p j).Prime := ⟨pr j⟩
    obtain ⟨a,ha⟩ := hj
    let v (k : Option κ) := k.elim (1 : ZMod (p j)) a
    have hr (i : ι) : ∑ k, (A i k : ZMod (p j)) * v k = 0 := by
      by_cases hi : I i
      · simp [A,hi,Fintype.sum_option,extra,v,ha i hi,mul_comm]
      · simp [A,hi]
    obtain ⟨k,Y,hk,hc,he⟩ := lift A v big hr
    refine ⟨Y none, ?_,fun t => Y (some t),?_⟩
    · intro h0
      have hn := hc none
      simp [h0,v] at hn
      exact hk hn.symm
    · intro i hi
      have hh := he i
      simp only [A,hi,ite_true,Fintype.sum_option,extra,Pi.neg_apply,neg_mul] at hh
      rw [mul_comm]
      conv_rhs => arg 2; ext; rw [mul_comm]
      exact (neg_add_eq_zero.mp hh)

assert_kernel_only span_iff
assert_kernel_only Span.compose
end Zakharov.Specialize
