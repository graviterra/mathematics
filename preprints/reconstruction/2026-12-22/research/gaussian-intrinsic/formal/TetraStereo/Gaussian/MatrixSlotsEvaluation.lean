import TetraStereo.Gaussian.MatrixSlotsPath

/-!
# Graviterra — evaluating a coefficient row on the solution space

On a tuple where the old relation agrees with a field element, all
powers of that element give a path in the relation. Each coefficient
row then acts exactly by its value in the field. The inverse of any
nonzero value still preserves the solution space.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Fixed
open Hat Function ScalarTable ScalarTerms
open Residual

variable {S : Hat.System} {J L : Type} [Field L] {D : Old (Space S)}
  {R : Set (J ⊕ J → Space S)} {k : ℕ}

structure Acts (D : Old (Space S)) (g : L →+* AddMonoid.End (Space S)) : Prop where
  has : ∀ z, (ambient S).alg.has (ScalarTerms.graph (g z))
  keep : ∀ z, Preserves D (g z)

def solution (R : Set (J ⊕ J → Space S)) (X : AddMonoid.End (Space S)) :=
  {v : J → Space S | Sum.elim v (X ∘ v) ∈ R}

def powers (g : L →+* AddMonoid.End (Space S)) (x : L) (k : ℕ)
    (v : J → Space S) : Rows k J → Space S :=
  fun a => g (x^a.1.val) (v a.2)

def value (c : Fin (k+1) → L) (x : L) : L := ∑ j, c j * x^j.val

def evaluate (g : L →+* AddMonoid.End (Space S)) (c : Fin (k+1) → L) :
    (Rows k J → Space S) →+ (J → Space S) :=
  weighted (g ∘ c) fun i j => (i,j)

variable {g : L →+* AddMonoid.End (Space S)} (A : Acts D g)
  {Q : Set (J → Space S)} (r : Relation D Q R) {x : L}

theorem powers_zero (g : L →+* AddMonoid.End (Space S)) (x : L) (k : ℕ)
    (v : J → Space S) : row 0 (powers g x k v) = v := by
  funext j
  change g (x^0) (v j) = v j
  rw [pow_zero,map_one]
  rfl

theorem eval_powers (g : L →+* AddMonoid.End (Space S))
    (c : Fin (k+1) → L) (x : L) (v : J → Space S) :
    evaluate g c (powers g x k v) = g (value c x) ∘ v := by
  funext j
  rw [evaluate,weighted_at,comp_apply,value,map_sum,Shear.OrbitTest.sum_eval]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; rfl

include A r

lemma Acts.bottom : Q ⊆ solution R (g x) :=
  fun v hv => r.contains v hv _ (r.bottom.keep _ (A.has x) (A.keep x) _ hv)

lemma Acts.invariant {v : J → Space S} (hv : v ∈ solution R (g x)) (a : L) :
    g a ∘ v ∈ solution R (g x) := by
  have eq : Sum.elim (g a ∘ v) (g x ∘ (g a ∘ v)) =
      g a ∘ Sum.elim v (g x ∘ v) := by
    funext j
    cases j with
    | inl => rfl
    | inr j =>
      change (g x * g a) (v j) = (g a * g x) (v j)
      rw [← map_mul,← map_mul,mul_comm]
  exact eq.symm ▸ r.graph.keep _ (A.has a) (A.keep a) _ hv

lemma Acts.candidate {v : J → Space S} (hv : v ∈ solution R (g x)) (k : ℕ) :
    powers g x k v ∈ path (span D (solution R (g x))) R k := by
  refine ⟨?_,?_⟩
  · rw [powers_zero]
    exact into hv
  intro i
  rw [edge_eq]
  have e : row i.succ (powers g x k v) = g x ∘ row i.castSucc (powers g x k v) := by
    funext j
    change g (x^(i.val+1)) (v j) = g x (g (x^i.val) (v j))
    rw [pow_succ',map_mul]
    rfl
  rw [e]
  exact A.invariant r hv (x^i.val)

#print axioms powers_zero
#print axioms eval_powers
#print axioms Acts.bottom
#print axioms Acts.invariant
#print axioms Acts.candidate

end Graviterra.MatrixSlots.Fixed
