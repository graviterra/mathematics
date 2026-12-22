import TetraStereo.Gaussian.Blocks
import TetraStereo.Gaussian.Nested

/-! Restrict the support universe to triples of disjoint finite blocks.
The atoms 3k and 3k+1 each name k+1 bits, 3k+2 names an independent bit.
Only products of a single generating cut with a disjoint join are used. -/
noncomputable section
open MeasureTheory Set
namespace Gaussian
open Tail Blocks

abbrev Read (k : ℕ) := Word k × Word k → Word k

/-- Dimension, the (O1) permutation action on a pair of words, the
nested (O2) law on the first axis, and the unary (A2) axiom. -/
structure Fragment (L : Type*) [Lattice L] [OrderBot L] where
  d : L → ℝ
  mono : Monotone d
  zero : d ⊥ = 0
  mass : ∀ X, d X ≤ 1
  modular : ∀ U V, d (U ⊔ V) + d (U ⊓ V) = d U + d V
  axis : ∀ k, Read k → ℝ → L
  full : ℕ → ℝ → L
  bit : ℕ → ℝ → L
  bell : Bell
  o1 : ∀ k (e : Equiv.Perm (Word k × Word k)), ∃ g : L ≃o L,
    (∀ U, d (g U) = d U) ∧ (∀ a, g (full k a) = full k a) ∧
    ∀ f a, g (axis k f a) = axis k (f ∘ e) a
  o2 : ∀ k, Nested bell d (axis k Prod.fst) (full k)
  bitLaw : ∀ k a, d (bit k a) = upper a
  con : Finset ℕ → L → Prop
  gen : Finset ℕ → L → Prop
  incl : ∀ {s X}, gen s X → con s X
  enlarge : ∀ {s t X}, s ⊆ t → con s X → con t X
  join : ∀ {s X Y}, con s X → con s Y → con s (X ⊔ Y)
  nil : con ∅ ⊥
  fst : ∀ k a, gen {3*k} (axis k Prod.fst a)
  snd : ∀ k a, gen {3*k+1} (axis k Prod.snd a)
  blockCut : ∀ k n a, gen {3*k,3*k+1} (axis k (report k n) a)
  bitCut : ∀ k a, gen {3*k+2} (bit k a)
  fresh : ∀ {s t X Y}, Disjoint s t → gen s X → con t Y → d (X ⊓ Y) = d X * d Y

namespace Fragment
variable {L : Type*} [Lattice L] [OrderBot L] (D : Fragment L)

theorem nonneg (U : L) : 0 ≤ D.d U := by
  rw [← D.zero]
  exact D.mono bot_le

def A (n : ℕ) := D.axis (block n) (report (block n) n)

theorem axisLaw {k : ℕ} {f g : Read k}
    (e : Function.Bijective (fun z => (f z,g z))) :
    Nested D.bell D.d (D.axis k f) (D.full k) := by
  obtain ⟨σ, hd, hh, ha⟩ := D.o1 k (Equiv.ofBijective _ e)
  have move (a : ℝ) : σ (D.axis k Prod.fst a) = D.axis k f a := ha _ _
  have h := D.o2 k
  constructor
  · intro a; rw [← move,hd,h.unit]
  · exact h.full
  · intro a; rw [← move,hd,h.fst]
  · intro a b; rw [← move, ← hh b, ← map_inf,hd,h.joint]

theorem law (n : ℕ) : Nested D.bell D.d (D.A n) (D.full (block n)) :=
  D.axisLaw (single _ _)

theorem pair_axis {k : ℕ} {f g : Read k}
    (e : Function.Bijective (fun z => (f z,g z))) (a b : ℝ) :
    D.d (D.axis k f a ⊓ D.axis k g b) = upper a * upper b := by
  obtain ⟨σ, hd, -, ha⟩ := D.o1 k (Equiv.ofBijective _ e)
  have h₁ : σ (D.axis k Prod.fst a) = D.axis k f a := ha _ _
  have h₂ : σ (D.axis k Prod.snd b) = D.axis k g b := ha _ _
  have dis : Disjoint ({3*k} : Finset ℕ) {3*k+1} := by simp
  have m := D.fresh dis (D.fst k a) (D.incl (D.snd k b))
  have u := (D.axisLaw e).unit a
  have v := (D.axisLaw (f := g) (g := f)
    (show Function.Bijective (fun z => (g z,f z)) from
      (Equiv.prodComm _ _).bijective.comp e)).unit b
  rw [← h₁,hd] at u
  rw [← h₂,hd] at v
  rw [← h₁, ← h₂, ← map_inf,hd,m,u,v]

#print axioms axisLaw
#print axioms pair_axis

theorem pair_A {i j : ℕ} (ne : i ≠ j) (a b : ℝ) :
    D.d (D.A i a ⊓ D.A j b) = upper a * upper b := by
  by_cases h : block i = block j
  · unfold A
    rw [h]
    exact D.pair_axis (Blocks.pair h rfl ne) a b
  have dis : Disjoint ({3*block i,3*block i+1} : Finset ℕ) {3*block j,3*block j+1} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]; omega
  exact (D.fresh dis (D.blockCut _ _ a) (D.incl (D.blockCut _ _ b))).trans
    (congrArg₂ (· * ·) ((D.law i).unit a) ((D.law j).unit b))

theorem pair_bit {i j : ℕ} (ne : i ≠ j) (a b : ℝ) :
    D.d (D.bit i a ⊓ D.bit j b) = upper a * upper b := by
  have dis : Disjoint ({3*i+2} : Finset ℕ) {3*j+2} := by
    simp only [Finset.disjoint_left, Finset.mem_singleton]; omega
  rw [D.fresh dis (D.bitCut _ _) (D.incl (D.bitCut _ b)), D.bitLaw, D.bitLaw]

theorem cross (i j : ℕ) (a b : ℝ) :
    D.d (D.A i a ⊓ D.bit j b) = upper a * upper b := by
  have dis : Disjoint ({3*block i,3*block i+1} : Finset ℕ) {3*j+2} := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]; omega
  exact (D.fresh dis (D.blockCut _ _ a) (D.incl (D.bitCut _ b))).trans
    (congrArg₂ (· * ·) ((D.law i).unit a) (D.bitLaw j b))

#print axioms pair_A
#print axioms pair_bit
#print axioms cross
end Fragment
end Gaussian
