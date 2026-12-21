import TetraStereo.Combinatorics.ProductPackets

/-! # Matrix replication on the original and replicated product paths

Each entry on each side is one reading on the full alphabet. Every
observer can choose different partitions at every factor. The copy
permutations are shared by all observers. Each packet has its own time
dilation. No comparison of parenthesizations is assumed.
-/
namespace Graviterra.LossGrid.Join
open Fintype CubeAdapt Radix SignedSelection Passage AlphabetPlacement GridMetric
  RankForcing RankForcing.Table
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S)
    (c : Clock) {d : ℕ} (A : Fin d → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (q : Fin d → ℕ)
variable (u : ∀ k, Fin (c.width k (card (∀ i, A i))) ↪ ℕ)
    (w : ∀ k, Fin (c.width k (card (∀ i, copies A q i))) ↪ ℕ)
    {κ : Type} {P : κ → ∀ i, ℝ → Setoid (A i)}
    {Q : κ → ∀ i, Fin (q i) → ℝ → Setoid (A i)}
    (p : ∀ j i, Path (P j i)) (r : ∀ j i t, Path (Q j i t))
    (f : ∀ s : Index q, Equiv.Perm (A s.1))

theorem product_replication (hd : 0 < d) (hq : ∀ i, 0 < q i)
    (same : ∀ j i t a x y, (P j i a).r x y ↔
      (Q j i t a).r (f ⟨i,t⟩ x) (f ⟨i,t⟩ y)) :
    Sample.AllTests (fun j => sample h c u (product_path (p j)))
      (fun j => sample h c w
        (product_path (fun i => packet A q hq (i := i) (r j i)))) := by
  let v := row c (copies A q) w
  have sep := disjoint c (copies A q) w
  let b : (Σ _ : κ, Fin d) → Fin d := Sigma.snd
  let l : List (Fin d) := Finset.univ.toList
  have nd : l.Nodup := Finset.univ.nodup_toList
  have all : ∀ i, i ∈ l := by simp [l]
  have a := alphabet_replication h (A := A) (fun _ => c) (row c A u) q (pos c A q v)
    b (fun j => p j.1 j.2) f (fun j => r j.1 j.2) hd hq (disjoint c A u)
    (copies_disjoint c A q v sep) (fun j => same j.1 j.2)
  have m := packet_tests h c A q v sep hq b (fun j => r j.1 j.2)
  refine (product_tests c u h p nd all).trans ?_
  refine ((a.trans (reverse_tests h m)).sumRows (fun _ => l)).trans ?_
  exact reverse_tests h (product_tests c (A := copies A q) w h
    (fun j i => packet A q hq (i := i) (r j i)) nd all)

#print axioms product_replication
end
end Graviterra.LossGrid.Join
