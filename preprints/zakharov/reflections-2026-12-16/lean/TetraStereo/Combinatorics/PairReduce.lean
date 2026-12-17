import TetraStereo.Combinatorics.PairExpose
import TetraStereo.Combinatorics.PairMidpoint

/-! # Uniform good reduction of points on a maximal support -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

theorem pair_vertex (b : Fin 5 → Row (Fin n)) (i : Fin n) :
    Represents b {i} (fun l => b l i) := by
  refine ⟨fun j => if j = i then 1 else 0,?_,?_,?_,?_⟩
  · intro j; by_cases h : j = i <;> simp [h]
  · intro j; by_cases h : j = i <;> simp [h]
  · simp
  · intro j; simp

theorem marker_distinct (hu : UnitConfig (fun i j => b j i))
    (rep : Represents b A q) (size : 1 < A.card) (t : Fin n) :
    (fun j => b j t) ≠ q := by
  intro eq
  have he : Represents b {t} q := eq ▸ pair_vertex b t
  have add : Represents b (A ∪ {t}) q := midpoint_rep rep he (fun _ => rfl)
  exact fresh_pair hu add (lt_of_lt_of_le size (card_le_card subset_union_left))
    ⟨t,mem_union_right _ (mem_singleton_self _)⟩ eq

theorem retain_values {ι : Type} [Fintype ι] (w : ι → ℤ) :
    ∃ N : ℕ, ∀ p > N, ∀ i, (w i : ZMod p) = 0 ↔ w i = 0 := by
  refine ⟨∑ i, (w i).natAbs, fun p hp i => ⟨?_,fun eq => by rw [eq,Int.cast_zero]⟩⟩
  intro eq
  by_contra ne
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq
  have le := Int.natAbs_le_of_dvd_ne_zero h ne
  rw [Int.natAbs_natCast] at le
  exact hp.not_ge (le.trans (single_le_sum (f:=fun i => (w i).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ i)))

theorem retain_points {ι : Type} [Fintype ι] (v : ι → Fin 5 → ℤ) :
    ∃ N : ℕ, ∀ p > N, ∀ i j, point p (v i) = point p (v j) → v i = v j := by
  obtain ⟨N,hN⟩ := retain_values (fun s : ι × ι × Fin 5 => v s.1 s.2.2 - v s.2.1 s.2.2)
  refine ⟨N,fun p hp i j e => ?_⟩
  funext k
  apply sub_eq_zero.mp
  apply (hN p hp (i,j,k)).mp
  rw [Int.cast_sub,sub_eq_zero]
  exact congrFun e k

theorem pair_normal (hf : Peak b F) :
    ∃ N : ℕ, ∀ p > N, ∃ (a : ZMod p) (u : Space p 5),
      (∀ i, a + ∑ j, u j * cloud p b i j = 0 ↔ i ∈ F) ∧
      (∀ {A q}, Represents b A q → A ⊆ F → a + ∑ j, u j * point p q j = 0) := by
  obtain ⟨c,y,van,out⟩ := pair_expose hf
  obtain ⟨N,hN⟩ := retain_values (fun i => c + ∑ j, y j * b j i)
  refine ⟨N,fun p hp => ⟨c,fun j => y j,?_,?_⟩⟩
  · intro i
    have iff : c + ∑ j, y j * b j i = 0 ↔ i ∈ F :=
      ⟨fun e => by by_contra hi; exact out i hi e,van i⟩
    simpa [cloud,reduce] using (hN p hp i).trans iff
  · intro A q hq af
    simpa [point] using congrArg (fun t : ℤ => (t : ZMod p)) (expose_value hq af van)

assert_kernel_only marker_distinct
assert_kernel_only pair_normal
assert_kernel_only retain_points
end Zakharov.Lattice
