import TetraStereo.Combinatorics.CubicTags
import TetraStereo.Combinatorics.CubicThird

/-! # At most one maximal support carries two distinct private points -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

open Module

def Doubled (b : Fin 5 → Row (Fin n)) (F : Finset (Fin n)) : Prop :=
  ∃ x y, Site b F x ∧ Site b F y ∧ x ≠ y

theorem Doubled.top (d : Doubled b F) (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) : carrierSpan b F = ⊤ := by
  obtain ⟨x,y,hx,hy,ne⟩ := d
  let z : Fin 2 → Fin 5 → ℤ := ![x,y]
  have sites : ∀ i, Site b F (z i) := by intro i; fin_cases i <;> assumption
  have inj : Function.Injective z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z,ne,ne.symm]
  have ind := private_classes ho hu (by omega) sites inj (by simp)
  have size : 2 ≤ finrank ℚ (carrierSpan b F) := by
    rw [← Fintype.card_fin 2,← finrank_span_eq_card ind]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (sites i).mem_span
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  exact le_trans (show finrank ℚ (ClassSpace b) ≤ 2 from
    (quartic_quotient_dim hu (by omega)).le.trans (by omega)) size

theorem doubled_unique (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (df : Doubled b F) (dg : Doubled b G) : F = G := by
  by_contra fg
  obtain ⟨H,s,hs,fh,gh⟩ := cubic_third ho hu hn F G
  have ftop := df.top ho hu hn
  have gtop := dg.top ho hu hn
  obtain ⟨q,_,hq,_⟩ := df
  obtain ⟨r,_,hr,_⟩ := dg
  apply no_three_tags ho hu hn hs hq hr fh.symm gh.symm fg
  · rw [ftop]; trivial
  · rw [gtop]; trivial

assert_kernel_only Doubled.top
assert_kernel_only doubled_unique
#print axioms Zakharov.Lattice.doubled_unique
end Zakharov.Lattice
