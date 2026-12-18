import TetraStereo.Combinatorics.GeoClass
import TetraStereo.Combinatorics.GeoClassLines
import TetraStereo.Combinatorics.WideCompletions

/-! # Triangular change of rows for two-stage patch lifting -/
namespace Zakharov.Specialize
open Finset Filter
open scoped Classical
variable {ι κ : Type} [Fintype κ] {p : ℕ} [Fact p.Prime]

theorem triangle (I : ι → Prop) (B : κ → ι → ℤ) (T Q : ι → ℤ)
    (Y Z : ι → ZMod p) (c : ZMod p) (a d : κ → ZMod p)
    (ht : ∀ i, I i → (T i : ZMod p) = Y i + ∑ k, a k * B k i)
    (hq : ∀ i, I i → (Q i : ZMod p) = Z i + c*T i + ∑ k, d k * B k i) :
    SameSpan I (fun k i => (extra (extra B T) Q k i : ZMod p))
      (Sum.elim (fun k i => (B k i : ZMod p)) (![Y,Z] : Fin 2 → ι → ZMod p)) := by
  constructor
  · intro t
    cases t with
    | inl k =>
      refine ⟨fun l => if l = some (some k) then 1 else 0,fun i _ => ?_⟩
      simp [extra]
    | inr k =>
      fin_cases k
      · refine ⟨fun j => j.elim 0 (fun l => l.elim 1 (fun m => -a m)),fun i hi => ?_⟩
        simp only [Fintype.sum_option,extra,Option.elim,Sum.elim_inr,
          zero_mul,one_mul,neg_mul,sum_neg_distrib]
        rw [ht i hi]
        ring_nf
        rfl
      · refine ⟨fun j => j.elim 1 (fun l => l.elim (-c) (fun m => -d m)),fun i hi => ?_⟩
        simp only [Fintype.sum_option,extra,Option.elim,Sum.elim_inr,
          one_mul,neg_mul,sum_neg_distrib]
        rw [hq i hi]
        ring_nf
        rfl
  · intro t
    cases t with
    | none =>
      refine ⟨Sum.elim (fun k => d k + c*a k) ![c,1],fun i hi => ?_⟩
      simp only [extra,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_two,
        Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
      rw [hq i hi,ht i hi]
      ring
    | some k =>
      cases k with
      | none =>
        refine ⟨Sum.elim a ![1,0],fun i hi => ?_⟩
        simp [extra,Fintype.sum_sum_type,Fin.sum_univ_two,ht i hi,add_comm]
      | some k =>
        refine ⟨fun j => if j = Sum.inl k then 1 else 0,fun i _ => ?_⟩
        simp [extra]

theorem decompose {B : κ → ι → ℤ} {I : ι → Prop} {T Q : ι → ℤ}
    {Y Z : ι → ZMod p} (a d : κ → ZMod p) (r s : ZMod p)
    (ht : ∀ i, I i → (T i : ZMod p) = Y i + ∑ k, a k * B k i)
    (hq : ∀ i, I i → (Q i : ZMod p) = (r * Y i + s * Z i) + ∑ k, d k * B k i) :
    Via (extra B T) Z I Q := by
  refine ⟨s,fun j => j.elim r (fun k => d k - r*a k),fun i hi => ?_⟩
  simp only [Fintype.sum_option,extra,Option.elim,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  rw [hq i hi,ht i hi]
  ring

theorem triangle_of_via {B : κ → ι → ℤ} {I : ι → Prop} {T Q : ι → ℤ}
    {Y Z : ι → ZMod p} (a : κ → ZMod p)
    (ht : ∀ i, I i → (T i : ZMod p) = Y i + ∑ k, a k * B k i)
    (hq : Via (extra B T) Z I Q) :
    ∃ s : ZMod p, SameSpan I (fun k i => (extra (extra B T) Q k i : ZMod p))
      (Sum.elim (fun k i => (B k i : ZMod p))
        (![Y,fun i => s*Z i] : Fin 2 → ι → ZMod p)) := by
  obtain ⟨s,b,hb⟩ := hq
  refine ⟨s, triangle I B T Q Y _ (b none) (fun k => a k) (fun k => b (some k)) ht ?_⟩
  intro i hi
  simpa [Fintype.sum_option,extra,add_assoc] using hb i hi

assert_kernel_only triangle_of_via
assert_kernel_only decompose
end Zakharov.Specialize

namespace Zakharov.Specialize
open Filter
open scoped Classical

theorem single {ι κ : Type} [Fintype ι] [Fintype κ] (B : κ → ι → ℤ)
    (I : ι → Prop) (D : Row ι → Prop)
    {α : Type} (u : Ultrafilter α) (p : α → ℕ)
    (pr : ∀ j, (p j).Prime) (large : ∀ M, ∀ᶠ j in (u : Filter α), M < p j)
    (y : ∀ j, ι → ZMod (p j))
    (via : ∀ r, D r → ∀ᶠ j in (u : Filter α), Via B (y j) I r) :
    ∃ Q : ι → ℤ, (∀ r, D r → Span (extra B Q) I r) ∧
      (∀ᶠ j in (u : Filter α), Via B (y j) I Q) := by
  by_cases h : ∀ r, D r → Span B I r
  · refine ⟨0,fun r hr => (h r hr).extend _,Eventually.of_forall fun j => ?_⟩
    exact ⟨0,0,fun i _ => by simp⟩
  push_neg at h
  obtain ⟨t,ht,nt⟩ := h
  have miss : ∀ᶠ j in (u : Filter α), ¬ModSpan (p j) B I t :=
    Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u p pr large).mpr nt)
  refine ⟨t,?_,via t ht⟩
  intro r hr
  apply (span_iff _ _ _ u p pr large).mpr
  apply ((via r hr).and ((via t ht).and miss)).mono
  intro j hj
  letI : Fact (p j).Prime := ⟨pr j⟩
  exact hj.1.swap hj.2.1 hj.2.2

assert_kernel_only single
end Zakharov.Specialize
