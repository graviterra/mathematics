import TetraStereo.Combinatorics.BundleMotion

/-! # Split an arbitrary signed schedule after simultaneous changes of charts -/
namespace Graviterra.Bundle
open CubeAdapt GridMetric SignedSelection RankForcing RankForcing.Table SignedOrbit
noncomputable section
variable {ι : Type} {b : ι → ℕ} {n : ℕ}
    (z : (Σ i, Fin (b i)) ≃ Fin n)

    {S : Rules} (h : Output S) (u : Fin n ↪ ℕ)
    (p : ∀ i, Equiv.Perm (Word (b i)))

lemma one_row (i : ι) (x : Fin (b i) → ℝ) :
    relabel h (lifted u (blockPerm z p)) ((standardFlat h ((port z i).trans u)).read x) =
      schedule h ((port z i).trans u) (p i) x := by
  let v := (port z i).trans u
  let g := lifted u (blockPerm z p)
  let a := lifted v (p i)
  let f := a⁻¹ * g
  have on (w : World) (j : Fin (b i)) : f.val w (v j) = w (v j) := by
    change (lifted v (p i).symm).val (g.val w) (v j) = _
    have e : g.val w ∘ v = p i (w ∘ v) := at_row z u p w i
    rw [lifted_at,e,Equiv.symm_apply_apply]
    rfl
  have off (w t : World) : SignedSelection.outside (Finset.univ.map v) w t ↔
      SignedSelection.outside (Finset.univ.map v) (f.val w) (f.val t) :=
    (keeps_rest z u p i w t).trans (fixed_outside v (p i).symm (g.val w) (g.val t)).symm
  have aeq := LossGrid.reroute_sum h v v f on off Finset.univ.toList x
  have e := congrArg (relabel h a) aeq
  rw [← relabel_mul,show a * f = g from mul_inv_cancel_left _ _] at e
  exact e

lemma iter_move (g : Perm) (F : ι → Flag (termRank S)) (l : List ι) :
    relabel h g (iter F l) = iter (fun i => relabel h g (F i)) l := by
  induction l with
  | nil => exact (rigid (⟨rename g,h.action _⟩ : Term.rankPermutations S)).zero
  | cons i l ih =>
    rw [iter,iter,← ih]
    exact act_add _ _ _

theorem schedule_rows [DecidableEq ι] (x : ∀ i, Fin (b i) → ℝ)
    {l : List ι} (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    schedule h u (blockPerm z p) (weights z x) =
      iter (fun i => schedule h ((port z i).trans u) (p i) (x i)) l := by
  rw [schedule,mixed,Bundle.split z h u x nd all,iter_move]
  simp_rw [one_row]

#print axioms one_row
#print axioms iter_move
#print axioms schedule_rows
end
end Graviterra.Bundle
