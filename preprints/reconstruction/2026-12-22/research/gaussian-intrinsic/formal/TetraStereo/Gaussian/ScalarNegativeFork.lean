import TetraStereo.Gaussian.ScalarNegativeSlices
import TetraStereo.Gaussian.ScalarCopiesBroadcast
import TetraStereo.Gaussian.ScalarMixTripleAction

/-!
# Graviterra — two unary kernels on five Gaussian copies

Take only the two tests that the first or the second coordinate vanishes.
Their closed rational diagram permits transfer from either of these
coordinates to any of the other three. It does not require equal treatment
of all five copies.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration

abbrev Five := Fin 5

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "W" => V Five u hu
local notation "S" => model Five u hu
local notation "B" => broadcast (I := Five) u hu
local notation "M" => mask (I := Five) u hu

def gate (i : Five) : Set (Unit → W) := {v | B i (v ()) = 0}

theorem gate_has {D : Old W} {i : Five} (h : D.has (ScalarTerms.graph (B i))) :
    D.has (gate u hu i) :=
  D.sub (fun b : Bool => if b then none else some ()) h

def tests : Reconstruction.Raw S where
  tests := {P | P = gate u hu 0 ∨ P = gate u hu 1}
  valid := by
    rintro _ (rfl|rfl)
    · exact gate_has u hu (broadcast_graph u hu 0)
    exact gate_has u hu (broadcast_graph u hu 1)

def candidate : W →+ W := M {0} + M {1} + M {1}

theorem candidate_graph : (ambient S).alg.has (ScalarTerms.graph (candidate u hu)) := by
  have e : candidate u hu = liftEnd S (maskStage u hu ({0} : Finset Five) +
      maskStage u hu ({1} : Finset Five) + maskStage u hu ({1} : Finset Five)) := by
    apply AddMonoidHom.ext
    intro v
    obtain ⟨f,rfl⟩ := onto _ v
    change M {0} (realize S f) + M {1} (realize S f) + M {1} (realize S f) = _
    unfold mask frame
    rw [liftEnd_apply,liftEnd_apply,liftEnd_apply,← map_add,← map_add]
    rfl
  rw [e]
  exact has_graph _ _

theorem first_value (x : W) : B 0 (candidate u hu x) = B 0 x := by
  change B 0 (M {0} x + M {1} x + M {1} x) = _
  rw [map_add,map_add,at_mask u hu x (Finset.mem_singleton_self 0),
    off_mask u hu x (show (0 : Five) ∉ ({1} : Finset Five) by decide),add_zero,add_zero]

theorem second_value (x : W) : B 1 (candidate u hu x) = B 1 x + B 1 x := by
  change B 1 (M {0} x + M {1} x + M {1} x) = _
  rw [map_add,map_add,at_mask u hu x (Finset.mem_singleton_self 1),
    off_mask u hu x (show (1 : Five) ∉ ({0} : Finset Five) by decide),zero_add]

theorem other_value {j : Five} (a : j ≠ 0) (b : j ≠ 1) (x : W) :
    B j (candidate u hu x) = 0 := by
  change B j (M {0} x + M {1} x + M {1} x) = 0
  rw [map_add,map_add,off_mask u hu x (Finset.mem_singleton.not.mpr a),
    off_mask u hu x (Finset.mem_singleton.not.mpr b),add_zero,add_zero]

theorem candidate_mask (s : Finset Five) (x : W) :
    candidate u hu (M s x) = M s (candidate u hu x) := by
  change M {0} (M s x) + M {1} (M s x) + M {1} (M s x) =
    M s (M {0} x + M {1} x + M {1} x)
  rw [map_add,map_add,mask_comm {0} s,mask_comm {1} s]

theorem placed {x : W} (a : B 0 x = 0) (b : B 1 x = 0) : candidate u hu x = 0 := by
  apply separate u hu
  intro i
  by_cases e : i = 0
  · subst i; exact (first_value u hu x).trans a
  by_cases f : i = 1
  · subst i; rw [second_value,b,add_zero]
  exact other_value u hu e f x

variable [Module ℚ (V Five u hu)]

theorem included {I : Type} [Fintype I] {P : Set (I → W)} (hp : (tests u hu).completed.has P) :
    (observed Five u hu).has P := by
  have t := contains_observed Five u hu
  apply (tests u hu).minimal t.linear t.rankClosed _ hp
  rintro _ (rfl|rfl)
  · exact gate_has u hu (has_frame u hu (codes Five) (fun _ => some 0))
  exact gate_has u hu (has_frame u hu (codes Five) (fun _ => some 1))

theorem generic : Admissible (tests u hu).completed (shear Five u hu) := by
  have h : Admissible (observed Five u hu) (shear Five u hu) := by
    simpa only [Cubic.orbit,pow_zero,pow_one] using ScalarChain.admissible
      (experiment Five u hu) (contains_observed Five u hu).linear
  exact ⟨h.graph,fun {_} [_] {_} hp => h.keep (included u hu hp),
    fun {_ _} [_] [_] {_ _} hp hz => h.avoids (included u hu hp) (included u hu hz)⟩

theorem keeps {T : W →+ W} (h : (ambient S).alg.has (ScalarTerms.graph T))
    (a : ∀ x, B 0 x = 0 → B 0 (T x) = 0) (b : ∀ x, B 1 x = 0 → B 1 (T x) = 0) :
    Preserves (tests u hu).completed T := by
  apply ((tests u hu).arithmetic_preserves (Reconstruction.asLinear T) h).mp
  rintro _ (rfl|rfl) v e
  · exact a _ e
  exact b _ e

theorem candidate_keeps : Preserves (tests u hu).completed (candidate u hu) :=
  keeps u hu (candidate_graph u hu) (fun x e => (first_value u hu x).trans e)
    (fun x e => by rw [second_value,e,add_zero])

theorem masked {J : Type} [Fintype J] {P : Set (J → W)} (hp : (tests u hu).completed.has P) : Masked P := by
  intro s
  have h (i : Five) (x : W) (e : B i x = 0) : B i (M s x) = 0 := by
    by_cases t : i ∈ s
    · exact (at_mask u hu x t).trans e
    exact off_mask u hu x t
  exact keeps u hu (mask_graph u hu s) (h _) (h _) hp

theorem transfer {i j : Five} (a : j ≠ 0) (b : j ≠ 1) {J : Type} [Fintype J]
    {P : Set (J → W)} (hp : (tests u hu).completed.has P) :
    diagonal P i ⊆ diagonal P j := by
  let e : Selector Five := fun k => if k = j then some i else none
  have id (x : W) : frame u hu e x = M {j} (B i x) := by
    obtain ⟨f,rfl⟩ := onto _ x
    rw [broadcast_raw,mask_raw]
    unfold frame
    rw [liftEnd_apply]
    apply congrArg
    funext n w k
    change (e k).elim 0 (f n w) = _
    by_cases t : k = j <;> simp [e,t]
  have p : Preserves (tests u hu).completed (frame u hu e) :=
    keeps u hu (T := frame u hu e) (has_graph _ (frameStage u hu e))
      (fun x _ => by rw [id]; exact off_mask u hu _ (Finset.mem_singleton.not.mpr a.symm))
      (fun x _ => by rw [id]; exact off_mask u hu _ (Finset.mem_singleton.not.mpr b.symm))
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,p hp x hx,?_⟩
  funext k
  change B j (frame u hu e (x k)) = B i (x k)
  rw [id,at_mask u hu _ (Finset.mem_singleton_self j),broadcast_twice]

#print axioms gate_has
#print axioms candidate_graph
#print axioms first_value
#print axioms second_value
#print axioms other_value
#print axioms candidate_mask
#print axioms placed
#print axioms included
#print axioms generic
#print axioms candidate_keeps
#print axioms masked
#print axioms transfer

end Graviterra.Gaussian.Cycle.Fork
end
