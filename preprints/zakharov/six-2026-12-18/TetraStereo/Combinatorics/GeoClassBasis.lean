import TetraStereo.Combinatorics.GeoClassJoint

/-!
# A single modular height suffices for any number of restricted row tests

For each patch that needs one new row choose an actual deficient test.
Solving the height equation backwards expresses the same height through
the distinguished test on that patch. There are only finitely many patches.
-/

namespace Zakharov.Specialize
open Finset Filter
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {p : ℕ} {B : κ → ι → ℤ} {y : ι → ZMod p}
  {I : ι → Prop} {r t : ι → ℤ}

def Via (B : κ → ι → ℤ) (y : ι → ZMod p) (I : ι → Prop) (r : ι → ℤ) : Prop :=
  ∃ a : ZMod p, ∃ b : κ → ZMod p,
    ∀ i, I i → (r i : ZMod p) = a*y i + ∑ k, b k * (B k i : ZMod p)

variable [Fact p.Prime]

omit [Fintype ι] in
theorem Via.inverse (h : Via B y I t) (bad : ¬ModSpan p B I t) :
    ∃ a : Option κ → ZMod p, a none ≠ 0 ∧
      ∀ i, I i → y i = ∑ k, a k * (extra B t k i : ZMod p) := by
  obtain ⟨a,b,hb⟩ := h
  have nz : a ≠ 0 := by
    intro ha
    apply bad
    exact ⟨b,fun i hi => by simpa [ha] using hb i hi⟩
  refine ⟨fun k => k.elim a⁻¹ (fun j => -(a⁻¹*b j)),inv_ne_zero nz,?_⟩
  intro i hi
  simp only [Fintype.sum_option,extra,Option.elim,hb i hi,neg_mul,mul_assoc,
    sum_neg_distrib,← mul_sum,mul_add,inv_mul_cancel_left₀ nz]
  ring

omit [Fintype ι] in
theorem Via.swap (h : Via B y I r) (g : Via B y I t) (bad : ¬ModSpan p B I t) :
    ModSpan p (extra B t) I r := by
  obtain ⟨a,b,hb⟩ := h
  obtain ⟨c,_,hc⟩ := g.inverse bad
  refine ⟨fun k => k.elim (a*c none) (fun j => a*c (some j)+b j),?_⟩
  intro i hi
  rw [hb i hi,hc i hi]
  simp only [Fintype.sum_option,extra,Option.elim,add_mul,mul_assoc,sum_add_distrib,
    ← mul_sum,mul_add]
  ring

/-- A modular supplement may vary arbitrarily with the prime. It suffices
for each fixed test to hold eventually, with no common cutoff over all tests. -/
theorem synchronize (B : κ → ι → ℤ) (D : BoundedRows ι)
    {α : Type} (u : Ultrafilter α) (p : α → ℕ)
    (pr : ∀ j, (p j).Prime) (large : ∀ M, ∀ᶠ j in (u : Filter α), M < p j)
    (y : ∀ j, ι → ZMod (p j))
    (via : ∀ I r, D I r → ∀ᶠ j in (u : Filter α), Via B (y j) I r) :
    ∃ Y : ι → ℤ, ∀ I r, D I r → Span (extra B Y) I r := by
  let Bad (I : ι → Prop) := ∃ t, D I t ∧ ¬Span B I t
  let Γ := Subtype Bad
  have pick (g : Γ) : ∃ t, D g.val t ∧ ¬Span B g.val t := g.property
  choose T hT nb using pick
  have miss (g : Γ) : ∀ᶠ j in (u : Filter α), ¬ModSpan (p j) B g.val (T g) :=
    Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u p pr large).mpr (nb g))
  have good (g : Γ) :
      ∀ᶠ j in (u : Filter α), Via B (y j) g.val (T g) ∧ ¬ModSpan (p j) B g.val (T g) :=
    (via _ _ (hT g)).and (miss g)
  have all := eventually_all.mpr good
  have lift := simultaneous B (fun g : Γ => g.val) T u p pr large
  obtain ⟨Y,hY⟩ := lift (all.mono fun j h => by
    letI : Fact (p j).Prime := ⟨pr j⟩
    exact ⟨y j, fun g => (h g).1.inverse (h g).2⟩)
  refine ⟨Y,fun I r hr => ?_⟩
  by_cases h : Span B I r
  · exact h.extend Y
  let g : Γ := ⟨I,r,hr,h⟩
  refine Span.compose ?_ (hY g)
  apply (span_iff _ _ _ u p pr large).mpr
  apply ((via _ _ hr).and (good g)).mono
  intro j hj
  letI : Fact (p j).Prime := ⟨pr j⟩
  exact hj.1.swap hj.2.1 hj.2.2

assert_kernel_only synchronize
end Zakharov.Specialize
