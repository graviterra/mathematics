import TetraStereo.Combinatorics.BundleLinear

/-! # Pack all the bit positions without changing any threshold test -/
namespace Graviterra.Bundle
open CubeAdapt GridMetric SignedSelection RankForcing RankForcing.Table SignedOrbit
noncomputable section
variable {ι : Type} {b : ι → ℕ} {n : ℕ}
    (z : (Σ i, Fin (b i)) ≃ Fin n)

def port (i : ι) : Fin (b i) ↪ Fin n :=
  ⟨fun j => z ⟨i,j⟩,fun _ _ e => by simpa using z.injective e⟩

def pack : (∀ i, Word (b i)) ≃ Word n where
  toFun x j := x (z.symm j).1 (z.symm j).2
  invFun y i j := y (port z i j)
  left_inv := by
    intro x
    funext i j
    dsimp [port]
    rw [Equiv.symm_apply_apply]
  right_inv := by
    intro y
    funext j
    simp [port]

def weights (x : ∀ i, Fin (b i) → ℝ) (j : Fin n) := x (z.symm j).1 (z.symm j).2

lemma on_port (x : ∀ i, Fin (b i) → ℝ) (i : ι) (j : Fin (b i)) :
    weights z x (port z i j) = x i j := by
  dsimp [weights,port]
  rw [Equiv.symm_apply_apply]

lemma bit (x : ∀ i, Word (b i)) (i : ι) (j : Fin (b i)) :
    pack z x (port z i j) = x i j := by
  dsimp [pack,port]
  rw [Equiv.symm_apply_apply]

lemma visible (x : ∀ i, Fin (b i) → ℝ) (t : ℝ) (a d : ∀ i, Word (b i)) :
    (∀ j, t ≤ weights z x j → pack z a j = pack z d j) ↔
      ∀ i j, t ≤ x i j → a i j = d i j := by
  constructor
  · intro h i j
    simpa only [on_port,bit] using h (port z i j)
  intro h j
  obtain ⟨⟨i,k⟩,rfl⟩ := z.surjective j
  exact (show t ≤ weights z x (port z i k) → pack z a (port z i k) = pack z d (port z i k) from by
    rw [on_port,bit,bit]
    exact h i k)

variable [DecidableEq ι] {S : Rules} (h : Output S) (u : Fin n ↪ ℕ)

theorem split (x : ∀ i, Fin (b i) → ℝ)
    {l : List ι} (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    (standardFlat h u).read (weights z x) =
      iter (fun i => (standardFlat h ((port z i).trans u)).read (x i)) l := by
  have a : weights z x = ∑ i ∈ l.toFinset, put (port z i) (x i) := by
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := z.surjective j
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (List.mem_toFinset.mpr (all i))]
    · simp [weights,put,Finset.sum_apply,port]
      rw [Equiv.symm_apply_apply]
    intro r _ ne
    rw [put,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro t _
    exact if_neg fun e => ne (congrArg Sigma.fst (z.injective e)).symm
  rw [a,rows h u _ nd]
  simp_rw [fragment]

#print axioms visible
#print axioms split
end
end Graviterra.Bundle
