import TetraStereo.Combinatorics.LeapGermSubset
import TetraStereo.Combinatorics.LeapGermGraph

/-! # Arbitrarily many individually essential strict carrier comparisons

One common direction is tested at n+1 ordered Z sites. The chain, its
rational coordinates, every axis and all other carrier comparisons are
the same for every deletion. The smaller infeasible family has n+2
individual comparisons on the unit sphere.
-/
namespace TetraStereo.Combinatorics.Universal.LeapGerm
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {v : ℚ}

theorem site_edges (k : Block n) :
    let s := site k
    Edge s.a s.b ∧ Adj s.a s.l₀ ∧ Adj s.a s.l₁ ∧ Adj s.b s.r₀ ∧ Adj s.b s.r₁ :=
  ⟨.inside k 0, .inr (.inside k 5), .inl (.inside k 6),
    .inl (.inside k 1), .inl (.inside k 7)⟩

theorem nonzero_frame (v : ℚ) (k : Block n) :
    positions n v (site k).b - positions n v (site k).a ≠ 0 ∧
    ∀ j, (site k).normals .Z (positions n v) j ≠ 0 := by
  change bond (pose n v k) ≠ 0 ∧ _
  simp only [rays_eq]
  have z : carrierZ ≠ 0 := norm_ne_zero_iff.mp (by rw [normZ]; norm_num)
  cases k with
  | none =>
    change bond anchor ≠ 0 ∧ ∀ j, ray anchor j ≠ 0
    rw [anchor_bond]
    refine ⟨neg_ne_zero.mpr z,fun j h => ?_⟩
    rw [anchor_ray] at h
    have e := congrArg (fun u : V => u 0) h
    norm_num [carrierX] at e
  | some i =>
    rw [grid_bond]
    constructor
    · intro eq
      have e := norm_tangent (param i)
      rw [eq,norm_zero] at e
      norm_num at e
    intro j
    rw [grid_ray]
    split
    · apply norm_ne_zero_iff.mp
      rw [norm_normal,radius]
      positivity
    exact z

theorem proper_subset (hn : 3 ≤ n) (h : Window n v) (T : Finset (Row n))
    (small : T.card < n+2) :
    ∃ m : V, ‖m‖^2 = 1 ∧ ∀ r ∈ T, chosen n v m r := by
  obtain ⟨card,_,pass⟩ := minimal_actual hn h
  have gap : ∃ r : Row n, r ∉ T := by
    by_contra! all
    rw [Finset.eq_univ_of_forall all,Finset.card_univ,card] at small
    exact lt_irrefl _ small
  obtain ⟨r,hr⟩ := gap
  obtain ⟨m,u,k⟩ := pass r
  exact ⟨m,u,fun j hj => k j (fun e => hr (e ▸ hj))⟩

theorem obstruction_for (hn : 3 ≤ n) (h : Window n v) :
    (¬ ∃ m : V, ∀ k : Block n, (reading k).Holds (positions n v) m) ∧
    (∀ i : Fin n, ∃ m : V, Omit v i m ∧
      ¬ Strict ((site (some i)).normals .Z (positions n v) 1) m) ∧
    Fintype.card (Row n) = n+2 ∧
    (¬ ∃ m : V, ‖m‖^2 = 1 ∧ ∀ r : Row n, chosen n v m r) ∧
    (∀ T : Finset (Row n), T.card < n+2 →
      ∃ m : V, ‖m‖^2 = 1 ∧ ∀ r ∈ T, chosen n v m r) := by
  obtain ⟨card,fail,_⟩ := minimal_actual hn h
  refine ⟨infeasible hn h,?_,card,fail,proper_subset hn h⟩
  intro i
  obtain ⟨m,hm⟩ := single_omission hn h i
  exact ⟨m,hm,omitted_fails hn h i hm⟩

theorem obstruction (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (Block n) = n+1 ∧
    (∀ a b : Atom n, Relation.ReflTransGen Adj a b) ∧
    (∀ k : Block n, let s := site k
      Edge s.a s.b ∧ Adj s.a s.l₀ ∧ Adj s.a s.l₁ ∧ Adj s.b s.r₀ ∧ Adj s.b s.r₁) ∧
    ∃ v : ℚ, Window n v ∧
      (∀ a b : Block n, level b = level a + 1 → pose n v b 5 = pose n v a (leave a) + Z) ∧
      (∀ k : Block n, positions n v (site k).b - positions n v (site k).a ≠ 0 ∧
        ∀ j, (site k).normals .Z (positions n v) j ≠ 0) ∧
      (¬ ∃ m : V, ∀ k : Block n, (reading k).Holds (positions n v) m) ∧
      (∀ i : Fin n, ∃ m : V, Omit v i m ∧
        ¬ Strict ((site (some i)).normals .Z (positions n v) 1) m) ∧
      Fintype.card (Row n) = n+2 ∧
      (¬ ∃ m : V, ‖m‖^2 = 1 ∧ ∀ r : Row n, chosen n v m r) ∧
      (∀ T : Finset (Row n), T.card < n+2 →
        ∃ m : V, ‖m‖^2 = 1 ∧ ∀ r ∈ T, chosen n v m r) := by
  obtain ⟨v,w⟩ := rational_tilt hn
  exact ⟨by simp [Block],connected,site_edges,v,w,bridge_exact v,
    nonzero_frame v,obstruction_for hn w⟩

assert_kernel_only site_edges
assert_kernel_only nonzero_frame
assert_kernel_only proper_subset
assert_kernel_only obstruction_for
assert_kernel_only obstruction
end
end TetraStereo.Combinatorics.Universal.LeapGerm
