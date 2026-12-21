import TetraStereo.Combinatorics.ProductLayout
import TetraStereo.Combinatorics.ProductPath
import TetraStereo.Combinatorics.BundleSchedule
import TetraStereo.Combinatorics.ProductSum

/-! # One change of coordinates for every path on this product -/
namespace Graviterra.LossGrid.Join
open CubeAdapt GridMetric Radix Fintype FrameRoute Passage
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (c : Clock) (A : ι → Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
variable {A} {P : ∀ i, ℝ → Setoid (A i)} (B : ∀ i, Code (P i))
    (u : ∀ k, Fin (c.width k (card (∀ i, A i))) ↪ ℕ)
variable {S : SignedSelection.Rules} (h : SignedSelection.Output S)
local notation "Y" => Family.series (universeOf h)
local notation "readout" => Series.reading (Family.series (universeOf h))

theorem same (C : Code (productPath P)) :
    C.value c h u = readout ((package c B u).sample h (fun _ => 1)) := by
  obtain ⟨K,dense,m⟩ := product_decode c B C (fun _ _ _ => Iff.rfl)
  refine TreeExtend.dense_same h (C.package c u) (package c B u) rfl rfl K dense
    (fun _ => 1) ?_
  intro k t v hv w hw
  refine (m k t v hv w hw).trans ?_
  exact (Bundle.visible (order c A k) (fun i => (B i).scores c k) t
    (fun i => (B i).chart c k (((c.product A).link k).symm v i))
    (fun i => (B i).chart c k (((c.product A).link k).symm w i))).symm

theorem cancel (k : ℕ) :
    align c A k * (coords c B k).symm =
      Bundle.blockPerm (order c A k) (fun i => ((B i).chart c k).symm) := by
  apply Equiv.ext
  intro y
  simp only [align,coords,Bundle.blockPerm,Equiv.Perm.mul_apply,Equiv.trans_apply,
    Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
  rfl

def move (k : ℕ) := lifted (u k) (align c A k)

theorem stage (k : ℕ) {l : List ι} (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    relabel h (move c u k) (((package c B u).sample h (fun _ => 1)).atStage k) =
      iter (fun i => (((B i).package c (row c A u i)).sample h (fun _ => 1)).atStage k) l := by
  rw [Paths.exact_stage]
  change relabel h (lifted (u k) (align c A k))
    (pathValue h (u k) (Equiv.refl _) (path (coords c B k) (values c B k))) = _
  rw [unsorted_value,schedule,mixed,← relabel_mul,← lifted_mul,cancel]
  simp_rw [Code.exact_stage]
  exact Bundle.schedule_rows (order c A k) h (u k) (fun i => ((B i).chart c k).symm)
    (fun i => (B i).scores c k) nd all

#print axioms same
#print axioms cancel
#print axioms stage
end
end Graviterra.LossGrid.Join
