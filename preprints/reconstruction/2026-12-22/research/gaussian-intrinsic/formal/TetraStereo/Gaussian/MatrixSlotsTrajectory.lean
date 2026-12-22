import TetraStereo.Gaussian.MatrixSlotsRecurrence

/-!
# Graviterra — subquotient separation by a polynomial dependency

If the generator satisfies a polynomial equation over a represented
field element with nonvanishing leading value, that element admits no
nonzero eigenvector modulo Q for an invariant relation on old tuples.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Fixed
open Hat Function ScalarTable ScalarTerms
open Residual

variable {S : Hat.System} {J L E : Type} [Field L] {D : Old (Space S)}
  {R : Set (J ⊕ J → Space S)} {k d : ℕ}
  {g : L →+* AddMonoid.End (Space S)}
  {Q : Set (J → Space S)} {x t : L}
  {c : Fin (d+1) → Fin (k+1) → L}

def trajectory (g : L →+* AddMonoid.End (Space S)) (t x : L) (d k : ℕ)
    (v : J → Space S) : Grid d k J → Space S :=
  fun p => powers g x k (g (t^p.1.val) ∘ v) p.2

lemma step (v : J → Space S) (i : Fin d) :
    row i.succ (trajectory g t x d k v) = g t ∘ row i.castSucc (trajectory g t x d k v) := by
  funext j
  change (g (x^j.1.val) * g (t^(i.val+1))) (v j.2) =
    (g t * (g (x^j.1.val) * g (t^i.val))) (v j.2)
  rw [← map_mul,← map_mul,← map_mul,pow_succ',mul_left_comm (x^j.1.val)]

lemma start (v : J → Space S) :
    row 0 (row 0 (trajectory g t x d k v)) = v := by
  change row 0 (powers g x k (g (t^0) ∘ v)) = v
  rw [powers_zero,pow_zero,map_one]
  rfl

lemma evaluate_trajectory (v : J → Space S) :
    combine g c (trajectory g t x d k v) =
      g (∑ i, value (c i) x * t^i.val) ∘ v := by
  rw [combination,map_sum]
  funext j
  rw [comp_apply,Shear.OrbitTest.sum_eval,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change evaluate g (c i) (powers g x k (g (t^i.val) ∘ v)) j = _
  rw [eval_powers,map_mul]
  rfl

variable [Fintype J] {C : E → Space S →+ Space S} {q : ℕ → E} {U : ℕ → Space S →+ Space S}

theorem separate (M : Setup (ambient S) D C q U) (A : Acts D g) (r : Relation D Q R)
    (generator : g t = U 0) (hc : ∀ i j, Central (ambient S) (g (c i j)))
    (eq : (∑ i, value (c i) x * t^i.val) = 0) (ne : value (c (Fin.last d)) x ≠ 0) :
    solution R (g x) = Q := by
  refine Set.Subset.antisymm ?_ (A.bottom r)
  intro v hv
  have inside : trajectory g t x d k v ∈ arrays R g D Q c x := by
    refine ⟨fun i => A.candidate r (A.invariant r hv (t^i.val)) k,?_⟩
    change combine g c (trajectory g t x d k v) ∈ Q
    rw [evaluate_trajectory,eq,_root_.map_zero]
    exact (ambient S).zero r.bottom.arithmetic
  have p := invariant_arrays (x := x) r hc
  have bottom := all_guard r.bottom k
  have h := companion M p.arithmetic bottom.arithmetic p.keep
    (initial A r) (bottom.keep _ (M.joint.has (.inr 0)) (M.keepU 0))
    (final_row A r hc ne) inside (fun i => by rw [← generator]; exact step v i)
  have a := h 0
  rwa [start] at a

#print axioms step
#print axioms start
#print axioms evaluate_trajectory
#print axioms separate

end Graviterra.MatrixSlots.Fixed
