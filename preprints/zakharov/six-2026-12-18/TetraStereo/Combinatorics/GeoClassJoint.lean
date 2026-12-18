import TetraStereo.Combinatorics.GeoClassSpan

/-!
# One new height simultaneously on every required support

The coefficient of the distinguished row is required to be nonzero. The
table of coefficients in the homogeneous system is fixed before choosing p.
-/

namespace Zakharov.Specialize
open Finset Filter
open scoped Classical

variable {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ]

private noncomputable def equation (B : κ → ι → ℤ) (I : γ → ι → Prop) (r : γ → ι → ℤ)
    (t : γ × ι) (a : ι ⊕ (γ × Option κ)) : ℤ :=
  if I t.1 t.2 then
    match a with
    | .inl i => if i = t.2 then -1 else 0
    | .inr (g,k) => if g = t.1 then extra B (r g) k t.2 else 0
  else 0

omit [Fintype ι] in
theorem Span.solve (B : κ → ι → ℤ) (I : ι → Prop) (r y : ι → ℤ)
    (a : Option κ → ℤ) (nz : a none ≠ 0)
    (h : ∀ i, I i → y i = ∑ k, a k * Specialize.extra B r k i) :
    Span (Specialize.extra B y) I r := by
  refine ⟨a none,nz,fun k => k.elim 1 fun j => -a (some j),?_⟩
  intro i hi
  simp only [Fintype.sum_option,Specialize.extra,Option.elim,h i hi,
    neg_mul,sum_neg_distrib,one_mul]
  ring

theorem simultaneous (B : κ → ι → ℤ) (I : γ → ι → Prop) (r : γ → ι → ℤ)
    {α : Type} (u : Ultrafilter α) (p : α → ℕ)
    (pr : ∀ j, (p j).Prime) (large : ∀ M, ∀ᶠ j in (u : Filter α), M < p j)
    (h : ∀ᶠ j in (u : Filter α), ∃ y : ι → ZMod (p j), ∀ g : γ,
      ∃ a : Option κ → ZMod (p j), a none ≠ 0 ∧
        ∀ i, I g i → y i = ∑ k, a k * (extra B (r g) k i : ZMod (p j))) :
    ∃ Y : ι → ℤ, ∀ g : γ, Span (extra B Y) (I g) (r g) := by
  let A := equation B I r
  obtain ⟨j,hj,big⟩ := (h.and (large
    ((1 + ∑ t, ∑ k, (A t k).natAbs)^Fintype.card (ι ⊕ (γ × Option κ))))).exists
  letI : Fact (p j).Prime := ⟨pr j⟩
  obtain ⟨y,hy⟩ := hj
  choose a nz ha using hy
  let v : ι ⊕ (γ × Option κ) → ZMod (p j) := Sum.elim y (fun t => a t.1 t.2)
  have hr (t : γ × ι) : ∑ k, (A t k : ZMod (p j)) * v k = 0 := by
    rcases t with ⟨g,i⟩
    by_cases hi : I g i
    · rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp [A,equation,hi,v,Finset.sum_ite_irrel,ha g i hi,mul_comm]
      ring
    · simp [A,equation,hi]
  obtain ⟨k,w,hk,hw,he⟩ := lift A v big hr
  refine ⟨fun i => w (.inl i), fun g => Span.solve B _ _ _ (fun i => w (.inr (g,i))) ?_ ?_⟩
  · intro hz
    have hh := hw (.inr (g,none))
    change w (.inr (g,none)) = 0 at hz
    rw [hz,Int.cast_zero] at hh
    exact mul_ne_zero hk (nz g) hh.symm
  · intro i hi
    have hh := he (g,i)
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at hh
    simp [A,equation,hi,ite_mul,Finset.sum_ite_irrel,mul_comm] at hh
    rw [Fintype.sum_option]
    exact neg_add_eq_zero.mp hh

assert_kernel_only simultaneous
end Zakharov.Specialize
