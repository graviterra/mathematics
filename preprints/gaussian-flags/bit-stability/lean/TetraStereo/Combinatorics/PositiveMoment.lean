import TetraStereo.Combinatorics.PositiveShear

/-! # Nonnegative cross moments between arbitrary positive bits

The spare position U is independent of both old readings. Updating U by
X xor U leaves the test reading Y fixed. Updating X by the very same
parity preserves the total with U. After cancellation this expresses X as
a parenthesized sum of three readings each orthogonal to Y. Only
superadditivity is used across different charts.
-/
namespace Graviterra.GridMetric
open SignedOrbit SignedSelection RankForcing RankForcing.Table Replication
noncomputable section
variable {S : Rules} (h : Output S)
local notation "G" => realized S

theorem wire_relabel (f g : Perm) (i : ℕ) (s : Bool) :
    relabel h f (wire h g i s) = wire h (f*g) i s := by
  unfold relabel wire
  rw [primitiveAct,rename_mul,Equiv.Perm.mul_apply]

theorem relabel_cross (g : Perm) (X Y : Flag (termRank S)) :
    cross (G) (relabel h g X) (relabel h g Y) = cross (G) X Y := by
  unfold relabel cross
  rw [act_law]

lemma positive_fixed {s : Finset ℕ} {l : Label} (p : l.sign = true)
    (b : Supported s l) {f : Perm} (e : ∀ x i, i ∈ s → f.val x i = x i) :
    rename f l = l := by
  obtain ⟨i,hi,g,hg,r⟩ := b
  rw [p] at r
  have eq (x : World) : g.val.symm (f.val.symm x) i = g.val.symm x i := by
    apply hg.2.inside _ _ _ i hi
    intro j hj
    exact (e (f.val.symm x) j hj).symm.trans (congrFun (f.val.apply_symm_apply x) j)
  rw [r]
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  change (g.val.symm (f.val.symm x) i = g.val.symm (f.val.symm y) i) ↔
    g.val.symm x i = g.val.symm y i
  rw [eq,eq]

lemma spare_cross {s : Finset ℕ} {j : ℕ} {l : Label}
    (d : j ∉ s) (b : Supported s l) (a : Bool) :
    cross (G) (primitiveFlag h l) (wire h 1 j a) = 0 := by
  have z : Disjoint s {j} := Finset.disjoint_singleton_right.mpr d
  unfold wire
  rw [rename_one,Equiv.Perm.one_apply]
  exact orthogonal h z (basedPrimitive h b) (basedPrimitive h (mark_supported (by simp) _ _))
    (normal_primitive h _) (normal_primitive h _)

theorem positive_base {l : Label} (p : l.sign = true) (i : ℕ) :
    0 ≤ cross (G) (primitiveFlag h l) (wire h 1 i true) := by
  obtain ⟨s,b⟩ := supported_exists l
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset (insert i s)
  have ne : j ≠ i := fun e => hj (by simp [e])
  have d : j ∉ s := fun e => hj (Finset.mem_insert_of_mem e)
  let u : Bool ↪ ℕ := ⟨fun t => if t then j else i,
    fun x y => by cases x <;> cases y <;> simp [ne,ne.symm]⟩
  let f := Shear.move u true
  let Y := primitiveFlag h l
  let U := wire h 1 j true
  let N := wire h 1 j false
  let X := wire h 1 i true
  let V := wire h f j true
  have fixed : relabel h f Y = Y := by
    have e : rename f l = l := positive_fixed p b fun x a ha =>
      Shear.off u x (fun k => d ((show a = j from k) ▸ ha))
    unfold relabel Y
    rw [primitiveAct,e]
  have a : cross (G) Y U = 0 := spare_cross h d b true
  have z : cross (G) Y N = 0 := spare_cross h d b false
  have v : cross (G) Y V = 0 := by
    have eq := relabel_cross h f Y U
    unfold U at eq
    rw [fixed,wire_relabel,mul_one] at eq
    exact eq.trans a
  have orth (t : Bool) : cross (G) (wire h 1 j t) X = 0 := by
    rw [cross_symm]
    unfold X wire
    rw [rename_one,Equiv.Perm.one_apply]
    simpa only [wire,rename_one,Equiv.Perm.one_apply] using
      spare_cross h (s := {i}) (j := j) (by simp [ne])
        (mark_supported (by simp) true 0) t
  have split : plus (G) U V = plus (G) U X := Shear.split h u
  have back : plus (G) (plus (G) U V) N = X := by
    rw [split]
    exact orthogonal_cancel (G) (wire_opposite h 1 j) (orth true) (orth false)
  have lower := cross_add (G) Y (plus (G) U V) N
  rw [back] at lower
  change 0 ≤ cross (G) Y X
  linarith only [a,z,v,lower,cross_add (G) Y U V]

theorem positive_cross (f g : Perm) (i j : ℕ) :
    0 ≤ cross (G) (wire h f i true) (wire h g j true) := by
  rw [← relabel_cross h g⁻¹,wire_relabel,wire_relabel,inv_mul_cancel]
  exact positive_base h (l := rename (g⁻¹ * f) (mark i true 0)) rfl j

#print axioms positive_fixed
#print axioms positive_base
#print axioms positive_cross
end
end Graviterra.GridMetric
