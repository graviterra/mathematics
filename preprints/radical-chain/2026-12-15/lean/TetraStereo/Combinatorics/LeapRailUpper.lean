import TetraStereo.Combinatorics.LeapRailConjugates
import TetraStereo.Combinatorics.UniversalFiberGeoField

/-! # Matching upper bounds for the joint fields

The first component serves as a pivot. Two products per ring suffice
to generate its full projector, since their product divided by the
nonzero pivot square gives the remaining off-diagonal entry.
-/
namespace TetraStereo.Combinatorics.Universal.Rail
open Patch.Fiber
open scoped IntermediateField
noncomputable section

def Degree (K : IntermediateField ℚ ℝ) (n : ℕ) :=
  FiniteDimensional ℚ K ∧ Module.finrank ℚ K = n

def fieldOf {ι : Type} (t : ι → ℝ) := IntermediateField.adjoin ℚ (Set.range t)

theorem field_mem {ι : Type} (t : ι → ℝ) (i : ι) : t i ∈ fieldOf t :=
  IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩

theorem field_le {ι : Type} {t : ι → ℝ} {K : IntermediateField ℚ ℝ}
    (h : ∀ i, t i ∈ K) : fieldOf t ≤ K := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

theorem primitive_from {K E : IntermediateField ℚ ℝ} {n : ℕ} {v : ℝ}
    (le : K ≤ E) (dim : FiniteDimensional ℚ E) (upper : Module.finrank ℚ E ≤ n)
    (mem : v ∈ K) (lower : n ≤ (minpoly ℚ v).natDegree) :
    Degree K n ∧ (minpoly ℚ v).natDegree = n ∧ ℚ⟮v⟯ = K := by
  obtain ⟨integ,b⟩ := degree_of_mem E (le mem)
  have sub : ℚ⟮v⟯ ≤ K := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr mem)
  have eq : ℚ⟮v⟯ = E := IntermediateField.eq_of_le_of_finrank_le (sub.trans le)
    (by rw [IntermediateField.adjoin.finrank integ]; exact upper.trans lower)
  have ke : K = E := le_antisymm le (eq ▸ sub)
  rw [ke]
  exact ⟨⟨dim,le_antisymm upper (lower.trans b)⟩,le_antisymm (b.trans upper) lower,eq⟩

variable {ι : Type}

theorem roots_upper (t : ι → ℝ) (sq : ∀ i, t i ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ))
    (s : Finset ι) : ∃ K : IntermediateField ℚ ℝ,
      (∀ i ∈ s, t i ∈ K) ∧ FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ 2^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥,by simp,inferInstance,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨K,mem,_,b⟩ := ih
    have a : t i ^ 2 ∈ K := (show (⊥ : IntermediateField ℚ ℝ) ≤ K from bot_le) (sq i)
    obtain ⟨E,sub,first,dim,b'⟩ := extend_square K a
    refine ⟨E,?_,dim,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact first
      exact sub (mem j h)
    rw [Finset.card_insert_of_notMem hi,pow_succ]
    exact b'.trans (Nat.mul_le_mul_right _ b)

variable [Fintype ι]

theorem joint_roots (t : ι → ℝ) (F : Flips t) (nz : ∀ i, t i ≠ 0)
    (sq : ∀ i, t i ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ)) :
    Degree (fieldOf t) (2^Fintype.card ι) ∧
    (minpoly ℚ (∑ i, t i)).natDegree = 2^Fintype.card ι ∧
    ℚ⟮∑ i, t i⟯ = fieldOf t := by
  obtain ⟨E,mem,dim,b⟩ := roots_upper t sq Finset.univ
  rw [Finset.card_univ] at b
  refine primitive_from (field_le (fun i => mem i (Finset.mem_univ i))) dim b ?_
    (sum_root_lower t F nz)
  exact (fieldOf t).sum_mem fun i _ => field_mem t i

theorem products_upper (t : ι → Fin 3 → ℝ) (nz : ∀ i j, t i j ≠ 0)
    (sq : ∀ i j, t i j ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ)) :
    ∃ K : IntermediateField ℚ ℝ,
      (∀ i j k, t i j * t i k ∈ K) ∧ FiniteDimensional ℚ K ∧
        Module.finrank ℚ K ≤ 4^Fintype.card ι := by
  let u (z : ι × Fin 2) := t z.1 0 * t z.1 z.2.succ
  have usq (z) : u z ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ) := by
    simp only [u,mul_pow]
    exact mul_mem (sq _ _) (sq _ _)
  obtain ⟨K,mem,dim,b⟩ := roots_upper u usq Finset.univ
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,mul_comm, pow_mul] at b
  refine ⟨K,?_,dim,b⟩
  intro i j k
  have di (l : Fin 3) : t i l * t i l ∈ K := by
    rw [← pow_two]
    exact (show (⊥ : IntermediateField ℚ ℝ) ≤ K from bot_le) (sq i l)
  have A (l : Fin 3) : t i 0 * t i l ∈ K := by
    fin_cases l
    · exact di 0
    · exact mem (i,0) (Finset.mem_univ _)
    · exact mem (i,1) (Finset.mem_univ _)
  have e : t i j * t i k = ((t i 0*t i j)*(t i 0*t i k))/(t i 0*t i 0) := by
    rw [eq_div_iff (mul_ne_zero (nz i 0) (nz i 0))]
    ring
  rw [e]
  exact div_mem (mul_mem (A j) (A k)) (di 0)

omit [Fintype ι] in
theorem root_single {t : ι → ℝ} (F : Flips t) (i : ι) (nz : t i ≠ 0)
    (sq : t i ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ)) :
    (minpoly ℚ (t i)).natDegree = 2 := by
  let u : Unit → ℝ := fun _ => t i
  have G : Flips u := by
    refine ⟨F.idx,F.finite,F.p,F.prime,F.inj,fun f => ?_⟩
    obtain ⟨g,h⟩ := F.run (fun _ => f ())
    exact ⟨g,fun _ => h i⟩
  simpa [u] using (joint_roots u G (fun _ => nz) (fun _ => sq)).2.1

assert_kernel_only joint_roots
assert_kernel_only products_upper
assert_kernel_only root_single
end
end TetraStereo.Combinatorics.Universal.Rail
