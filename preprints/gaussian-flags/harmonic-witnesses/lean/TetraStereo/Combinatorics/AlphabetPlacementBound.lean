import TetraStereo.Combinatorics.AlphabetPlacementLimit

/-!
# A uniform-in-threshold bound for the matched source and copy cuts

All matching choices precede the path choices. A common-chain model
on each finite carrier suffices. There is no free edge estimate, signed
decomposition hypothesis or lower bound on the finite-stage variances.
-/
namespace Graviterra.AlphabetPlacement.Diagram
open Alphabet GridMetric Replication Real Filter SignedOrbit SignedSelection Expression
open scoped Topology
noncomputable section
variable {d : ℕ} {q : Fin d → ℕ} (D : Diagram q)

theorem matchSeries (hd : 0 < d) (hq : ∀ i, 0 < q i) :
    ∃ f : ∀ n, ∀ j : Index q, D.source n j.1 ≃ D.target n j,
    ∃ P : ∀ n, Layout q (D.source n) (D.target n) (f n),
    ∀ n, 0 < n → D.uniformError (P n) := by
  have one (n : ℕ) :
      ∃ f : ∀ j : Index q, D.source n j.1 ≃ D.target n j,
      ∃ P : Layout q (D.source n) (D.target n) f,
      0 < n → D.uniformError P := by
    by_cases hn : 0 < n
    · obtain ⟨f,P,u⟩ := D.placeAll hn hd hq
      exact ⟨f,P,fun _ => u⟩
    · obtain ⟨f,P,_⟩ := D.place n hd hq
      exact ⟨f,P,fun e => False.elim (hn e)⟩
  choose f P u using one
  exact ⟨f,P,u⟩

variable {f : ∀ n, ∀ j : Index q, D.source n j.1 ≃ D.target n j}
  (P : ∀ n, Layout q (D.source n) (D.target n) (f n))
  (j : Index q) {X : Type} {v : ℝ → (D.toFormat j).space → X} {first : ℝ}
  {L : Type} [CompleteLattice L] {R : Rank L} {G : Geometry R}
  (M : ∀ n, Readings G (Cube ((P n).src j.1)))

theorem geometric (u : ∀ n, 0 < n → D.uniformError (P n))
    (h : LossPath v first) (s : Schedule (events v first))
    (hp : 0 < gram (overlap v (min first 0)) s.form s.form) :
    let b := gram (overlap v (min first 0)) s.form s.form / 2
    ∀ᶠ k : ℕ in atTop, ∀ a, cutGap (D.leftFlag P j M h s.form (2^k))
      (D.rightFlag P j M h s.form (2^k)) a ≤
      (2 * (√(2 * π * b))⁻¹ + 2 * D.cost j * (s.times.map s.weight).sum^2) * rate^k := by
  have limit := (D.gramBoth P j h s.form s.form).1.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  filter_upwards [limit.eventually (lt_mem_nhds (half_lt_self hp))] with k hk
  intro a
  obtain ⟨z,eq,m⟩ := (M (2^k)).variance (D.before P j h (2^k)) (s.form.normed (2^k))
  refine D.cutError G (P (2^k)) (k := k) rfl (u _ (by positivity)) j h (M (2^k)).incidence
    (scale G (1 / √((2^k:ℕ):ℝ)) ((M (2^k)).signed s.start)) s.weight s.positive s.times
    (D.leftFlag P j M h s.form (2^k)) (D.rightFlag P j M h s.form (2^k)) ?_ ?_ (half_pos hp) ?_ m a
  · exact (M (2^k)).assembled (D.before P j h (2^k)) s (2^k)
  · exact (M (2^k)).assembled (D.after P j h (2^k)) s (2^k)
  · rw [eq]
    exact le_of_lt hk

#print axioms matchSeries
#print axioms geometric
end
end Graviterra.AlphabetPlacement.Diagram
