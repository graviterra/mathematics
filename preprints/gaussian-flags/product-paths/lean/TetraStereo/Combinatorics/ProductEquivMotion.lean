import TetraStereo.Combinatorics.LossReroute
import TetraStereo.Combinatorics.SampleAction

/-! # A local motion for two sequences of equally wide cubes

The physical supports agree as sets. Their enumerations may differ.
The motion is fixed before any paths or large comparison sets are chosen.
-/
namespace Graviterra.LossGrid.Across
open Fintype Filter Topology CubeAdapt FrameRoute GridMetric SignedSelection Passage
noncomputable section

theorem reorder {d : ℕ} (u v : Fin d ↪ ℕ)
    (same : Finset.univ.map u = Finset.univ.map v) :
    ∃ g : SignedOrbit.Perm, SignedOrbit.Within (Finset.univ.map u) g.val ∧
      (∀ x i, g.val x (v i) = x (u i)) ∧
      ∀ x y, outside (Finset.univ.map u) x y ↔
        outside (Finset.univ.map v) (g.val x) (g.val y) := by
  let E := Equiv.setCongr (congrArg (fun s : Finset ℕ => (s : Set ℕ)) same.symm)
  let r := ((FairBridge.positions v).trans E).trans (FairBridge.positions u).symm
  have hit (i : Fin d) : u (r i) = v i :=
    congrArg Subtype.val ((FairBridge.positions u).apply_symm_apply (E (FairBridge.positions v i)))
  let g := lifted u (Equiv.arrowCongr r (Equiv.refl Bool))
  have hg : SignedOrbit.Within (Finset.univ.map u) g.val := lift_scope u _
  refine ⟨g,hg,?_,?_⟩
  · intro x i
    rw [← hit]
    unfold g
    rw [lifted_at]
    simp
  · intro x y
    rw [← same]
    constructor <;> intro a i hi
    · rw [hg.1.outside _ _ hi,hg.1.outside _ _ hi]
      exact a i hi
    · simpa only [hg.1.outside _ _ hi] using a i hi

variable {S : SignedSelection.Rules} (h : Output S)
local notation "readout" => Series.reading (Family.series (universeOf h))

theorem dense_motion {m n : ℕ → ℕ} (eq : m = n)
    (u : ∀ k, Fin (m k) ↪ ℕ) (v : ∀ k, Fin (n k) ↪ ℕ)
    (same : ∀ k, Finset.univ.map (u k) = Finset.univ.map (v k))
    (f : ∀ k, Word (m k) ≃ Word (n k)) :
    ∃ g : ℕ → SignedOrbit.Perm, (∀ k, SignedOrbit.Within (Finset.univ.map (u k)) (g k).val) ∧
      ∀ (X : Paths (fun k => Word (m k)) m) (Y : Paths (fun k => Word (n k)) n),
        X.ref = (fun _ => Equiv.refl _) → Y.ref = (fun _ => Equiv.refl _) →
        X.rows.u = u → Y.rows.u = v →
        ∀ K : ∀ k, Finset (Word (m k)),
          Tendsto (fun k => ((K k).card : ℝ) / card (Word (m k))) atTop (𝓝 1) →
          (∀ k t x, x ∈ K k → ∀ y, y ∈ K k →
            ((X.P k t).r x y ↔ (Y.P k t).r (f k x) (f k y))) →
          act (Sample.action h g) (readout (X.sample h (fun _ => 1))) =
            readout (Y.sample h (fun _ => 1)) := by
  subst n
  choose r scope vis rest using fun k => reorder (u k) (v k) (same k)
  let g := fun k => lifted (v k) (f k) * r k
  refine ⟨g,fun k => SignedOrbit.Within.mul ?_ (scope k),?_⟩
  · rw [same k]
    exact lift_scope _ _
  intro X Y rx ry ux uy K d t
  let T : Paths (fun k => Word (m k)) m := { X with rows := { X.rows with u := v } }
  have transferred := TreeExtend.dense_equal h T Y (rx.trans ry.symm) uy.symm
    K d f (fun _ => 1) t
  rw [Sample.action_read]
  refine Eq.trans (congrArg readout ?_) transferred
  refine Sample.stage_ext h fun k => ?_
  change relabel h (g k) (schedule h (X.rows.u k)
      (routed (X.ref k) (X.base k) 1) (X.rows.x k)) =
    schedule h (v k) (routed (X.ref k) (X.base k) ((f k).trans 1)) (X.rows.x k)
  unfold g
  rw [ux,relabel_mul,reroute_schedule h (u k) (v k) (r k) (vis k) (rest k),rx]
  change relabel h (lifted (v k) (f k)) (schedule h (v k) (X.base k) (X.rows.x k)) =
    schedule h (v k) (f k * X.base k) (X.rows.x k)
  unfold schedule mixed
  rw [lifted_mul,relabel_mul]

#print axioms reorder
#print axioms dense_motion
end
end Graviterra.LossGrid.Across
