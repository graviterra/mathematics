import TetraStereo.Combinatorics.FairBridgeSelector

/-! # Transport a level by its answer partition, with arbitrary spectators -/
namespace Graviterra.Switching
open GridMetric RankForcing RankForcing.Table SignedSelection Replication BorrowedBit
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {S : Rules} (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S
local notation "J" => Bits (Fin n)
local notation "α" => Equiv.Perm (Bits ι)

def panel (p : α) (s : Finset ι) := schedule h u p (CubePaths.indicator s)

lemma shift_panel (p q : α) (s : Finset ι) :
    panel h u (p*q) s = onCube h u p (panel h u q s) := by
  unfold panel
  simp only [chart_eq]
  exact onCube_mul h u p.bijective q.bijective _

lemma shift_sq (p q r : α) (s t : Finset ι) :
    sq (G) (panel h u (p*q) s) (panel h u (p*r) t) =
    sq (G) (panel h u q s) (panel h u r t) := by
  rw [shift_panel,shift_panel]
  exact ((family h u).rigid _ p.bijective).iso _ _

lemma identity (x : ι → ℝ) : schedule h u 1 x = (standardFlat h u).read x := by
  rw [chart_eq]
  let B := (family h u).product
  have eq := B.comp 1 1 (B.read x)
  rw [one_mul] at eq
  apply (sq_sep (G) _ _).mp
  change sq (G) (B.move 1 (B.read x)) (B.read x) = 0
  have iso : sq (G) (B.move 1 (B.move 1 (B.read x))) (B.move 1 (B.read x)) =
      sq (G) (B.move 1 (B.read x)) (B.read x) :=
    ((family h u).rigid _ (1 : α).bijective).iso _ _
  rw [← eq,sq_same] at iso
  exact iso.symm

def Agree (s : Finset ι) (x y : Bits ι) : Prop := ∀ i ∈ s, x i = y i

omit [Fintype ι] [DecidableEq ι] in
lemma view_iff (s : Finset ι) (x y : Bits ι) :
    CubePaths.view s x = CubePaths.view s y ↔ Agree s x y :=
  ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun e => funext fun i => e i i.property⟩

lemma same_panel {p q : α} {s : Finset ι}
    (e : ∀ x y, Agree s (p.symm x) (p.symm y) ↔ Agree s (q.symm x) (q.symm y)) :
    panel h u p s = panel h u q s := by
  have d : CubePaths.Respects (p⁻¹ * q) s := by
    intro x y
    rw [view_iff,view_iff]
    simpa only [q.symm_apply_apply] using e (q x) (q y)
  have t : panel h u (p⁻¹ * q) s = panel h u 1 s := by
    rw [panel,panel,identity,chart_eq]
    exact CubePaths.level (family h u).product calibrated_half d
  have z := congrArg (onCube h u p) t
  rw [← shift_panel,← shift_panel,mul_inv_cancel_left,mul_one] at z
  exact z.symm

lemma invariant {p : α} {s : Finset ι} (e : ∀ x y, Agree s (p x) (p y) ↔ Agree s x y) :
    panel h u p s = panel h u 1 s := by
  apply same_panel
  intro x y
  simpa using (e (p.symm x) (p.symm y)).symm

set_option maxHeartbeats 550000 in
lemma insert_coord (p : α) (s : Finset ι) (i j : ι) (hi : i ∉ s) (hj : j ∉ s)
    (fi : ∀ x, p x j = x i) (base : panel h u p s = panel h u 1 s) :
    panel h u p (insert i s) = panel h u 1 (insert j s) := by
  have z : onCube h u p (wire h 1 (u i) true) = wire h 1 (u j) true := by
    unfold onCube
    rw [show permutation p = p from Equiv.ext (permutation_apply p.bijective)]
    apply relabel_bit
    refine SignedOrbit.Label.ext rfl rfl (Setoid.ext fun x y => ?_)
    obtain ⟨x,rfl⟩ := (lifted u p).val.surjective x
    obtain ⟨y,rfl⟩ := (lifted u p).val.surjective y
    rw [SignedOrbit.rename_rel]
    change x (u i) = y (u i) ↔ (lifted u p).val x (u j) = (lifted u p).val y (u j)
    rw [lifted_at,lifted_at,fi,fi]; rfl
  have ins (d : ι) (hd : d ∉ s) : panel h u 1 (insert d s) =
      plus (G) (wire h 1 (u d) true) (panel h u 1 s) := by
    rw [panel,panel,identity,identity]
    exact flat_insert h u d true hd
  have tr (t : Finset ι) : panel h u p t = onCube h u p (panel h u 1 t) := by
    simpa only [mul_one] using shift_panel h u p 1 t
  rw [tr,ins i hi,ins j hj]
  rw [tr s] at base
  rw [← z]
  unfold onCube relabel at base ⊢
  rw [act_add,base]

#print axioms insert_coord
#print axioms same_panel
#print axioms invariant
end
end Graviterra.Switching
