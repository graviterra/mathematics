import TetraStereo.Combinatorics.EmptySimplexLowerCount
import TetraStereo.Combinatorics.EmptySimplexLowerFive

/-!
# The pair at prime five as actual lattice-point counts

Both simplices are instances of the homogeneous integer lattice model.
The coefficient computation counts every lattice point of every dilation
via the general residue and vertex-multiset equivalence.
-/

namespace EmptySimplexFive

open EmptySimplex Finset

abbrev Balanced (G : Matrix) : Prop :=
  ∀ x y : ZMod 5, (∑ i, (x * (G i).1 + y * (G i).2)) = 0

abbrev HeightSix (G : Matrix) : Prop :=
  ∀ x y, x ≠ 0 ∨ y ≠ 0 → 6*5 ≤ weight G x y

def simplex (G : Matrix) (h : Balanced G) : Simplex 15 where
  D := 5
  pos := by decide
  H := (encode G).range
  degree := by
    intro c hc
    obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp hc
    exact h z.1 z.2

def standardSimplex := simplex standard standard_rows.2.1
def exceptionalSimplex := simplex exceptional exceptional_rows.2.1

private theorem faithful {G : Matrix} (h : HeightSix G) :
    Function.Injective (encode G) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra hn
  have hw : 6*5 ≤ ∑ i, (encode G z i).val := h z.1 z.2 (by
    by_contra! hxy
    exact hn (Prod.ext hxy.1 hxy.2))
  rw [hz] at hw
  simp at hw

theorem simplex_properties {G : Matrix} (hb : Balanced G) (hh : HeightSix G) :
    Clear (simplex G hb) 6 ∧ Plane (simplex G hb) 5 ∧
      Nat.card ↥(simplex G hb).H = 25 := by
  have inj := faithful hh
  refine ⟨(clear_iff _ _).mpr ?_, ⟨encode G, inj, fun z => ⟨z, rfl⟩⟩, ?_⟩
  · intro c hc hn
    obtain ⟨z,rfl⟩ := AddMonoidHom.mem_range.mp (show c ∈ (encode G).range from hc)
    exact hh z.1 z.2 (by
      by_contra! hxy
      have hz : z = 0 := Prod.ext hxy.1 hxy.2
      exact hn (hz ▸ map_zero (encode G)))
  · let f : ZMod 5 × ZMod 5 → ↥(simplex G hb).H := fun z => ⟨encode G z, ⟨z,rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · exact fun _ _ he => inj (congrArg Subtype.val he)
      · rintro ⟨c,hc⟩
        obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp (show c ∈ (encode G).range from hc)
        exact ⟨z,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
      Fintype.card_prod, ZMod.card]

theorem layer_count {G : Matrix} (hb : Balanced G) (hh : HeightSix G) (j : ℕ) :
    Nat.card (Layer (simplex G hb) j) = coefficient G j := by
  let f : ↥(univ.filter (fun z : ZMod 5 × ZMod 5 => weight G z.1 z.2 = 5*j)) →
      Layer (simplex G hb) j :=
    fun z => ⟨encode G z.val, ⟨z.val,rfl⟩,
      (mem_filter.mp z.property).2.trans (Nat.mul_comm _ _)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      exact Subtype.ext (faithful hh (congrArg Subtype.val huv))
    · rintro ⟨c,hc,hj⟩
      obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp (show c ∈ (encode G).range from hc)
      exact ⟨⟨z, mem_filter.mpr ⟨mem_univ _, hj.trans (Nat.mul_comm _ _)⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

theorem all_dilations {G : Matrix} (hb : Balanced G) (hh : HeightSix G) (m : ℕ) :
    Nat.card {x // Point (simplex G hb) m x} = seriesTerm G m := by
  rw [point_count (n := 14)]
  simp only [seriesTerm, layer_count hb hh]

/-- The two quotients both have order 25 and contain a plane over F₅.
    Both simplices have only vertex sums in dilations below six. -/
theorem both_clear :
    (Clear standardSimplex 6 ∧ Plane standardSimplex 5 ∧ Nat.card ↥standardSimplex.H = 25) ∧
    (Clear exceptionalSimplex 6 ∧ Plane exceptionalSimplex 5 ∧
      Nat.card ↥exceptionalSimplex.H = 25) :=
  ⟨simplex_properties standard_rows.2.1 standard_rows.1,
   simplex_properties exceptional_rows.2.1 exceptional_rows.1⟩

theorem equal_small_dilations {m : ℕ} (hm : m < 6) :
    Nat.card {x // Point standardSimplex m x} =
      Nat.card {x // Point exceptionalSimplex m x} := by
  rw [standardSimplex, exceptionalSimplex, all_dilations _ standard_rows.1,
      all_dilations _ exceptional_rows.1]
  exact same_before_six hm

theorem sixth_dilation :
    Nat.card {x // Point standardSimplex 6 x} = 38778 ∧
    Nat.card {x // Point exceptionalSimplex 6 x} = 38781 := by
  rw [standardSimplex, exceptionalSimplex, all_dilations _ standard_rows.1,
      all_dilations _ exceptional_rows.1]
  exact sixth_counts

assert_kernel_only simplex_properties
assert_kernel_only layer_count
assert_kernel_only all_dilations
assert_kernel_only both_clear
assert_kernel_only equal_small_dilations
assert_kernel_only sixth_dilation

end EmptySimplexFive
