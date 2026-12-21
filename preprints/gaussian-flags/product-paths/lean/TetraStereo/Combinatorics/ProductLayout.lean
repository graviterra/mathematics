import TetraStereo.Combinatorics.Unsorted
import TetraStereo.Combinatorics.BundleRows
import TetraStereo.Combinatorics.ProductDensityDecode

/-! # Read a product through separate digit charts on one grid -/
namespace Graviterra.LossGrid.Join
open CubeAdapt GridMetric Radix Fintype FrameRoute Passage
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (c : Clock) (A : ι → Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

def order (k : ℕ) :
    (Σ i, Fin (c.width k (card (A i)))) ≃ Fin (c.width k (card (∀ i, A i))) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sigma,card_fin,c.width_pi A k]; simp)

def align (k : ℕ) : Equiv.Perm (c.Bits (∀ i, A i) k) :=
  ((c.product A).link k).symm.trans (Bundle.pack (order c A k))

def row (u : ∀ k, Fin (c.width k (card (∀ i, A i))) ↪ ℕ) (i : ι) (k : ℕ) :
    Fin (c.width k (card (A i))) ↪ ℕ := (Bundle.port (order c A k) i).trans (u k)

lemma disjoint (u : ∀ k, Fin (c.width k (card (∀ i, A i))) ↪ ℕ) (k : ℕ) :
    Pairwise fun i j => Disjoint (Finset.univ.map (row c A u i k))
      (Finset.univ.map (row c A u j k)) := by
  intro i j ne
  apply Finset.disjoint_left.mpr
  intro t e f
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp e
  obtain ⟨y,_,s⟩ := Finset.mem_map.mp f
  exact ne (congrArg Sigma.fst ((order c A k).injective ((u k).injective s))).symm

variable {A} {P : ∀ i, ℝ → Setoid (A i)} (B : ∀ i, Code (P i))
    (u : ∀ k, Fin (c.width k (card (∀ i, A i))) ↪ ℕ)

def coords (k : ℕ) : Equiv.Perm (c.Bits (∀ i, A i) k) :=
  (((c.product A).link k).symm.trans (Equiv.piCongrRight
    (fun i => (B i).chart c k))).trans (Bundle.pack (order c A k))

def values (k : ℕ) := Bundle.weights (order c A k) (fun i => (B i).scores c k)

lemma bound : ∃ M : ℝ, ∀ k i, |times (cuts (coords c B k) (values c B k))
    (n := c.width k (card (∀ i, A i))) i| ≤ envelope c M k := by
  choose m hm using fun i => (B i).envelope_exists c
  obtain ⟨M,e⟩ := (Set.finite_range m).bddAbove
  refine ⟨M,fun k => unsorted_bound _ _ ?_⟩
  intro j
  obtain ⟨⟨i,t⟩,rfl⟩ := (order c A k).surjective j
  have b := hm i k t
  rw [(B i).times_eq] at b
  unfold values
  rw [show order c A k ⟨i,t⟩ = Bundle.port (order c A k) i t from rfl,Bundle.on_port]
  exact b.trans (div_le_div_of_nonneg_right (e (Set.mem_range_self i)) (Real.sqrt_nonneg _))

def package : Paths (c.Bits (∀ i, A i)) (fun k => c.width k (card (∀ i, A i))) where
  ref _ := Equiv.refl _
  P k := cuts (coords c B k) (values c B k)
  path _ := LossGrid.path _ _
  rows := Rows.ofClock c (Fintype.card_pos (α := ∀ i, A i)) (fun _ => Fintype.card_fin _)
    u (fun k => times (cuts (coords c B k) (values c B k))) (bound c B).choose_spec
  weights _ := rfl

#print axioms disjoint
#print axioms bound
#print axioms package
end
end Graviterra.LossGrid.Join
