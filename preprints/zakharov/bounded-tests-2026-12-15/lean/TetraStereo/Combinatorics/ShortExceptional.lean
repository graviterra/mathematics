import TetraStereo.Combinatorics.ShortHeight
import TetraStereo.Combinatorics.ShortBasis

/-!
# Every bad prime has a geometric witness

A nonconstant zero sum on the reduction of a unit configuration forces
a rank loss on at most d+1 of the labels actually used. When the affine
span has dimension d, that set extends to a simplex whose nonzero
normalized volume is divisible by the prime. Neither implication is
asserted in reverse.
-/

namespace Zakharov.Short
open ShortDet EmptySimplexPacking
open scoped Classical

variable {ι : Type} {d p : ℕ} [Fact p.Prime] {X : Configuration ι d}

theorem loss_on_list (hX : UnitConfig X) (f : Fin p → ι)
    (hz : ∑ i, reduce p X (f i) = 0) (hm : ∃ i j, f i ≠ f j) :
    ∃ m ≤ d+1, ∃ a : Fin m ↪ ι, (∀ i, ∃ j, f j = a i) ∧
      LinearIndependent ℚ ((base (fun i j => (X i j : ℚ))).row ∘ a) ∧
      ¬LinearIndependent (ZMod p) ((base (reduce p X)).row ∘ a) := by
  obtain ⟨S,hS,r,hq,hp⟩ := lost_test hX f hz hm
  obtain ⟨m,hm',a,ha,hn⟩ := affine_loss (fun i : ↥S => X i.val) r hq hp
  exact ⟨m,hm',a.trans ⟨Subtype.val,Subtype.val_injective⟩,
    fun i => (hS _).mp (a i).property,ha,hn⟩

/-- Divisibility of all maximal minors on a small support, in any ambient rank. -/
theorem bad_minor (hX : UnitConfig X) (hb : ¬ Hollow p (reduce p X)) :
    ∃ m ≤ d+1, ∃ a : Fin m ↪ ι,
      (∃ b : Fin m ↪ Option (Fin d), ((integerBase X).submatrix a b).det ≠ 0) ∧
      ∀ b : Fin m → Option (Fin d), (p : ℤ) ∣ ((integerBase X).submatrix a b).det := by
  unfold Hollow at hb
  push Not at hb
  obtain ⟨f,hz,i,j,hij⟩ := hb
  obtain ⟨m,hm,a,_,hq,hp⟩ := loss_on_list hX f hz ⟨i,j,hij⟩
  exact ⟨m,hm,a,loss_minor X a hq hp⟩

variable [Fintype ι]

theorem bad_simplex (hX : UnitConfig X) (hb : ¬ Hollow p (reduce p X))
    (hfull : (base (fun i j => (X i j : ℚ))).rank = d+1) :
    ∃ a : Fin (d+1) ↪ ι, ∃ b : Fin (d+1) ≃ Option (Fin d),
      ((integerBase X).submatrix a b).det ≠ 0 ∧
      (p : ℤ) ∣ ((integerBase X).submatrix a b).det := by
  unfold Hollow at hb
  push Not at hb
  obtain ⟨f,hz,i,j,hij⟩ := hb
  obtain ⟨m,_,g,_,hq,hp⟩ := loss_on_list hX f hz ⟨i,j,hij⟩
  obtain ⟨a,_,h⟩ := loss_simplex X g hq hp hfull
  exact ⟨a,h⟩

theorem simplex_test (hX : UnitConfig X)
    (hfull : (base (fun i j => (X i j : ℚ))).rank = d+1)
    (test : ∀ (a : Fin (d+1) ↪ ι) (b : Fin (d+1) ≃ Option (Fin d)),
      ((integerBase X).submatrix a b).det ≠ 0 →
      ¬ (p : ℤ) ∣ ((integerBase X).submatrix a b).det) : Hollow p (reduce p X) := by
  by_contra hb
  obtain ⟨a,b,hn,hd⟩ := bad_simplex hX hb hfull
  exact test a b hn hd

assert_kernel_only loss_on_list
assert_kernel_only bad_minor
assert_kernel_only bad_simplex
assert_kernel_only simplex_test
#print axioms Zakharov.Short.bad_simplex

end Zakharov.Short
