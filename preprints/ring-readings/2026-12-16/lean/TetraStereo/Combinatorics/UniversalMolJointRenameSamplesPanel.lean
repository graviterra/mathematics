import TetraStereo.Combinatorics.UniversalMolJointRenameSamples
import Mathlib.Data.Fintype.Perm

/-!
# Finite panels of exact readings with erasures and arbitrary replacements

The bases can be fixed before seeing the poses, even before choosing a
subgroup of the permutations. Each unerased reading is an exact real.
The conclusion characterizes all consistent solutions. It does not bound
roundoff or supply an efficient algorithm for finding a solution.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep
open HexagonStrip

noncomputable section

variable {n m : ℕ} (G : Scheme n) (base : Fin m → ℝ) (p q : Fin n → V)

def panel (p : Fin n → V) : Fin m → ℝ := fun i => signal G (base i) p

theorem continuous_panel : Continuous (panel G base) :=
  continuous_pi fun i => continuous_signal G (base i)

theorem agreement_bound (inj : Function.Injective base) (h : ¬ Related G p q) :
    (Finset.univ.filter fun i => panel G base p i = panel G base q i).card ≤ budget G := by
  let s := Finset.univ.filter fun i => panel G base p i = panel G base q i
  have sub : s.image base ⊆ exceptional G p q := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact collision G p q h (Finset.mem_filter.mp hi).2
  have le := (Finset.card_le_card sub).trans (exceptional_bound G p q)
  rw [Finset.card_image_of_injective _ inj] at le
  exact le

theorem exact_panel (inj : Function.Injective base) (enough : budget G < m) :
    panel G base p = panel G base q ↔ Related G p q := by
  refine ⟨?_,fun h => funext fun i => invariant G (base i) p q h⟩
  intro eq
  by_contra ne
  have le := agreement_bound G base p q inj ne
  simp only [eq,Finset.filter_true,Finset.card_univ,Fintype.card_fin] at le
  exact enough.not_ge le

/-- Erased positions are known. The positions of the other corrupted
symbols are unknown, and may differ for two candidate explanations. -/
def Fits (erased : Finset (Fin m)) (errors : ℕ) (received : Fin m → ℝ) (p : Fin n → V) :=
  ∃ bad : Finset (Fin m), bad.card ≤ errors ∧
    ∀ i ∉ erased, i ∉ bad → panel G base p i = received i

theorem correct (inj : Function.Injective base)
    {erased : Finset (Fin m)} {errors : ℕ} {received : Fin m → ℝ}
    (enough : budget G + erased.card + 2 * errors < m)
    (sent : Fits G base erased errors received p) :
    Fits G base erased errors received q ↔ Related G p q := by
  obtain ⟨a,ha,readA⟩ := sent
  constructor
  · rintro ⟨b,hb,readB⟩
    by_contra ne
    let s := Finset.univ.filter fun i => panel G base p i = panel G base q i
    have sub : Finset.univ ⊆ s ∪ erased ∪ a ∪ b := by
      intro i _
      simp only [Finset.mem_union]
      by_cases h : i ∈ erased
      · exact .inl (.inl (.inr h))
      by_cases u : i ∈ a
      · exact .inl (.inr u)
      by_cases v : i ∈ b
      · exact .inr v
      exact .inl (.inl (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (readA i h u).trans (readB i h v).symm⟩)))
    have size := Finset.card_le_card sub
    rw [Finset.card_univ,Fintype.card_fin] at size
    have bound : s.card ≤ budget G := agreement_bound G base p q inj ne
    have u := Finset.card_union_le s erased
    have v := Finset.card_union_le (s ∪ erased) a
    have w := Finset.card_union_le (s ∪ erased ∪ a) b
    omega
  intro h
  exact ⟨a,ha,fun i hi hz => (invariant G (base i) p q h).symm.trans (readA i hi hz)⟩

def positive (i : Fin m) : ℝ := (i.val : ℝ) + 1

theorem positive_inj : Function.Injective (positive (m := m)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))

theorem integer_panel :
    Continuous (panel G (positive (m := budget G + 1))) ∧
    (panel G (positive (m := budget G + 1)) p = panel G positive q ↔ Related G p q) :=
  ⟨continuous_panel _ _,exact_panel _ _ _ _ positive_inj (Nat.lt_succ_self _)⟩

/-- A uniform size bound for all symmetry policies on n labels. -/
def allowance (n : ℕ) := (Nat.factorial n) ^ 2 * (n^2 + n^4 - 1)

theorem budget_le : budget G ≤ allowance n := by
  let perm : ↥G.moves.toFinset → Equiv.Perm (Fin n) := fun g =>
    Equiv.ofBijective g.val (G.bijective (List.mem_toFinset.mp g.property))
  have inj : Function.Injective perm := by
    intro g h e
    exact Subtype.ext (funext fun i => congrArg (fun f : Equiv.Perm (Fin n) => f i) e)
  have bound := Fintype.card_le_of_injective perm inj
  rw [Fintype.card_coe,Fintype.card_perm,Fintype.card_fin] at bound
  have len : (labels n).length = n^2 + n^4 := by
    have size {J : Type} (xs : List J) :
        (xs.product xs).length = xs.length * xs.length := List.length_product _ _
    simp only [labels,List.length_append,List.length_map,size,List.length_finRange]
    ring
  rw [budget,allowance,len]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound _)

theorem uniform_correction
    {erased : Finset (Fin m)} {errors : ℕ} {received : Fin m → ℝ}
    (enough : allowance n + erased.card + 2 * errors < m)
    (sent : Fits G positive erased errors received p) :
    Fits G positive erased errors received q ↔ Related G p q :=
  correct G _ p q positive_inj (by have := budget_le G; omega) sent

end

assert_kernel_only continuous_panel
assert_kernel_only agreement_bound
assert_kernel_only exact_panel
assert_kernel_only correct
assert_kernel_only positive_inj
assert_kernel_only integer_panel
assert_kernel_only budget_le
assert_kernel_only uniform_correction

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep
