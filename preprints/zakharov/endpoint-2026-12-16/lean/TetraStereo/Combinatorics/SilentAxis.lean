import TetraStereo.Combinatorics.ActiveCubic
import TetraStereo.Combinatorics.SlotRank

/-! # A symmetric cubic annihilated by five dimensions of forms

One scalar entry determines the entire tensor. Once the missing direction
is fixed, replace its three slots in succession using symmetry.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module

abbrev Ix := Option (Fin 5)

theorem form_dim : finrank ℚ Form5 = 6 := by
  rw [finrank_fintype_fun_eq_card,Fintype.card_option,Fintype.card_fin]

theorem one_axis (W : Submodule ℚ Form5) (big : 5 ≤ finrank ℚ W) :
    ∃ e : Ix, ∀ L : Form5 →ₗ[ℚ] ℚ, W ≤ LinearMap.ker L →
      L (Pi.single e 1) = 0 → ∀ i, L (Pi.single i 1) = 0 := by
  by_cases top : W = ⊤
  · exact ⟨none,fun L le _ i => LinearMap.mem_ker.mp (le (by simp [top]))⟩
  obtain ⟨e,he⟩ : ∃ e : Ix, (Pi.single e 1 : Form5) ∉ W := by
    by_contra! h
    apply top
    apply top_unique
    intro x _
    have eq : x = ∑ i, x i • (Pi.single i 1 : Form5) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [eq]
    exact Submodule.sum_mem W (fun i _ => W.smul_mem _ (h i))
  refine ⟨e,?_⟩
  intro L le hz i
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le
    (fun bad => he (bad (LinearMap.mem_ker.mpr hz))))
  have kt : LinearMap.ker L = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm
    (Submodule.finrank_le _) (by rw [form_dim];omega))
  exact LinearMap.mem_ker.mp (show (Pi.single i 1 : Form5) ∈ LinearMap.ker L by simp [kt])

def sqIndex (j k : Ix) : Sym Ix 2 := ⟨{j,k},by simp⟩

def cubIndex (i j k : Ix) := prependCubic i (sqIndex j k)

theorem swap01 (i j k : Ix) : cubIndex i j k = cubIndex j i k :=
  Subtype.ext (Multiset.cons_swap i j {k})

theorem swap12 (i j k : Ix) : cubIndex i j k = cubIndex i k j :=
  Subtype.ext (congrArg (Multiset.cons i) (Multiset.cons_swap j k 0))

noncomputable def testCubic (u : Cubic5) (j k : Ix) : Form5 →ₗ[ℚ] ℚ where
  toFun a := lowerCubic a u (sqIndex j k)
  map_add' a b := by simp [lowerCubic,add_mul,sum_add_distrib]
  map_smul' c a := by simp [lowerCubic,mul_add,mul_sum,mul_assoc]

theorem test_single (u : Cubic5) (i j k : Ix) :
    testCubic u j k (Pi.single i 1) = u (cubIndex i j k) := by
  change ∑ a, (Pi.single i 1 : Form5) a * u (cubIndex a j k) = _
  simp [Pi.single_apply]

theorem silent_axis (rank : 5 ≤ normalRank f (nontrivialPeaks b)) :
    ∃ e : Ix, ∀ u : Cubic5, (∀ G ∈ nontrivialPeaks b, lowerCubic (f G) u = 0) →
      u (cubIndex e e e) = 0 → u = 0 := by
  obtain ⟨e,he⟩ := one_axis _ rank
  refine ⟨e,?_⟩
  intro u hu hz
  have step (i j k : Ix) (h : u (cubIndex e j k) = 0) : u (cubIndex i j k) = 0 := by
    rw [← test_single u i j k]
    apply he
    · apply Submodule.span_le.mpr
      rintro _ ⟨G,hg,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun (hu G hg) (sqIndex j k))
    · rwa [test_single]
  funext l
  obtain ⟨i,j,k,h⟩ := Multiset.card_eq_three.mp l.property
  rw [show l = cubIndex i j k from Subtype.ext h]
  apply step
  rw [swap01]
  apply step
  rw [swap12,swap01]
  exact step _ _ _ hz

assert_kernel_only silent_axis
end Zakharov.Lattice
