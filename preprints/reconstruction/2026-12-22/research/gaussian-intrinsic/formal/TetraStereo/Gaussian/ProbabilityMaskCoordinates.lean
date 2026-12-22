import TetraStereo.Gaussian.ProbabilityMaskRank
import TetraStereo.Gaussian.MatrixSlotsRank

/-!
# Graviterra — the algebra of moving prefix sets

Selectors are allowed to depend on depth. Equality on a set in the fixed
ultrafilter implies literal equality of the associated projections.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter

abbrev Region := ∀ n, Finset (Bits (depth n))

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)
local notation "S" => gaussian I u hu
local notation "op" => operation I u hu

def proj (A : Region) := op (fun n => MatrixSlots.select (A n))

def stable {J : Type} (P : Set (J → Space S)) := ∀ f : Family, ∀ v ∈ P, op f ∘ v ∈ P

theorem graph (f : Family) : (ambient S).alg.has (ScalarTerms.graph (op f)) :=
  operation_graph I u hu f

theorem has (A : Region) : (ambient S).alg.has (ScalarTerms.graph (proj I u hu A)) :=
  graph I u hu _

theorem congr {f g : Family} (e : ∀ᶠ n in u, f n = g n) : op f = op g := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := onto S y
  unfold operation
  rw [liftEnd_apply,liftEnd_apply,realizes_eq]
  unfold Tiny
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [show ∀ᶠ n in along S, f n = g n from e] with n hn
  have eq : ops I u hu f n = ops I u hu g n :=
    congrArg (fun m => repeatFrame I (slotMap (available n) m)) hn
  simp [cost,eq,size]

theorem agree {A B : Region} (e : ∀ᶠ n in u, A n = B n) : proj I u hu A = proj I u hu B := by
  apply congr
  filter_upwards [e] with n h
  rw [h]

theorem top : proj I u hu (fun _ => Finset.univ) = 1 := by
  rw [proj,← operation_one I u hu]
  congr 1
  funext n p
  simp [MatrixSlots.select]

variable {A B C : Region}
local notation "π₀" => proj I u hu

theorem inside (h : ∀ n, A n ⊆ B n) : π₀ A * π₀ B = π₀ A := by
  rw [proj,proj,operation_mul]
  congr 1
  funext n p
  by_cases e : p ∈ A n
  · simp [MatrixSlots.select,e,h n e]
  simp [MatrixSlots.select,e]

theorem over (h : ∀ n, A n ⊆ B n) : π₀ B * π₀ A = π₀ A := by
  rw [proj,proj,operation_mul]
  congr 1
  funext n p
  by_cases e : p ∈ A n
  · simp [MatrixSlots.select,e,h n e]
  by_cases b : p ∈ B n <;> simp [MatrixSlots.select,e,b]

theorem outside (h : ∀ n, Disjoint (A n) (B n)) : π₀ A * π₀ B = 0 := by
  rw [proj,proj,operation_mul,← operation_zero I u hu]
  congr 1
  funext n p
  by_cases e : p ∈ A n
  · simp [MatrixSlots.select,e,Finset.disjoint_left.mp (h n) e]
  simp [MatrixSlots.select,e]

theorem plus (h : ∀ n, Disjoint (A n) (B n)) :
    π₀ (fun n => A n ∪ B n) = π₀ A + π₀ B := by
  unfold proj
  rw [← operation_disjoint_sum]
  · congr 1
    funext n p
    by_cases a : p ∈ A n <;> by_cases b : p ∈ B n <;>
      simp [MatrixSlots.select,a,b,Option.orElse]
  intro n p
  by_cases e : p ∈ A n
  · exact Or.inr (by simp [MatrixSlots.select,Finset.disjoint_left.mp (h n) e])
  exact Or.inl (by simp [MatrixSlots.select,e])

#print axioms graph
#print axioms has
#print axioms congr
#print axioms agree
#print axioms top
#print axioms inside
#print axioms over
#print axioms outside
#print axioms plus

end Graviterra.ProbabilityMask
end
