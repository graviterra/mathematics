import TetraStereo.Combinatorics.LossRerouteGuard

/-! # Exact boundary for transporting by visible bits alone

A schedule is invariant under all changes that fix its visible bits
precisely when every coefficient is nonnegative. A spare bit and a
single shear detect each negative coefficient separately.
-/
namespace Graviterra.LossGrid
open GridMetric SignedSelection SignedOrbit RankForcing RankForcing.Table CubePaths
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S)
  {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι ↪ ℕ)
local notation "E" => realized S

private theorem flat_neg (x : ι → ℝ) (i : ι) :
    cross (E) ((standardFlat h u).read x) (wire h 1 (u i) false) = -x i := by
  rw [← flat_single]
  change cross (E) (linear h u Finset.univ.toList x) (linear h u Finset.univ.toList _) = _
  rw [linear_dot h u Finset.univ.nodup_toList,Finset.toList_toFinset]
  simp [signed,indicator]

private theorem flat_spare (x : ι → ℝ) {j : ℕ} (a : j ∉ Finset.univ.map u) :
    cross (E) ((standardFlat h u).read x) (wire h 1 j true) = 0 := by
  have b := linear_local h u Finset.univ.toList x
  have d : Disjoint (Finset.univ.map u) {j} := Finset.disjoint_singleton_right.mpr a
  unfold wire
  rw [rename_one,Equiv.Perm.one_apply]
  exact orthogonal h d b.based (basedPrimitive h (mark_supported (by simp) _ _))
    b.generated.normal (normal_primitive h _)

/-- The test can depend on the coordinate, but not on its weight. -/
theorem shear_bound (i : ι) :
    ∃ (g : Perm) (V : GridMetric.Flag (termRank S)), (∀ z j, g.val z (u j) = z (u j)) ∧
      ∀ x : ι → ℝ, cross (E) ((standardFlat h u).read x) V ≤ x i ∧
        cross (E) (relabel h g ((standardFlat h u).read x)) V = 0 := by
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset (Finset.univ.map u)
  have ne (a : ι) : u a ≠ j := fun e => hj (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,e⟩)
  let w : Bool ↪ ℕ := ⟨fun b => if b then j else u i,fun a b =>
    by cases a <;> cases b <;> simp [ne i,(ne i).symm]⟩
  let g := Shear.move w true
  let V := wire h g j true
  refine ⟨g,V,fun z a => Shear.off w z (ne a),fun x => ⟨?_,?_⟩⟩
  · have o : plus (E) (wire h 1 (u i) false) V = origin (E) := by
      apply (sq_sep (E) _ _).mp
      have d : cross (E) (wire h 1 (u i) false) V = -1 := (shear_test h w).1
      rw [plus_energy,d,wire_energy]
      unfold V
      rw [wire_energy]
      norm_num
    have b := opposite_bound (E) o ((standardFlat h u).read x)
    rw [flat_neg] at b
    linarith only [b]
  have a : V = relabel h g (wire h 1 j true) := by rw [wire_relabel,mul_one]
  rw [a,relabel_cross,flat_spare _ _ _ hj]

/-- Nonnegative schedules transport using just the visible coordinates. -/
theorem visible_transport (v : ι ↪ ℕ) (g : Perm) (e : ∀ z i, g.val z (v i) = z (u i))
    (p : Equiv.Perm (BorrowedBit.Bits ι)) (x : ι → ℝ) (pos : ∀ i, 0 ≤ x i) :
    relabel h g (schedule h u p x) = schedule h v p x := by
  unfold schedule mixed
  rw [← relabel_mul]
  apply (sq_sep (E) _ _).mp
  refine le_antisymm ?_ (cost_nonneg _ _ _)
  refine (equal_cost h u v (g * lifted u p) (lifted v p) x pos (δ := 0) ?_).trans
    (by rw [mul_zero])
  intro i _
  have match_bit (z : World) : (g * lifted u p).val.symm z (u i) =
      (lifted v p).val.symm z (v i) := by
    have d : g.val.symm z ∘ u = z ∘ v := by
      funext j
      exact (e (g.val.symm z) j).symm.trans (congrFun (g.val.apply_symm_apply z) _)
    change (lifted u p.symm).val (g.val.symm z) (u i) = (lifted v p.symm).val z (v i)
    rw [lifted_at,lifted_at,d]
  have m : rename (g * lifted u p) (mark (u i) true 0) =
      rename (lifted v p) (mark (v i) true 0) := by
    refine Label.ext rfl rfl (Setoid.ext fun a b => ?_)
    change (g * lifted u p).val.symm a (u i) = (g * lifted u p).val.symm b (u i) ↔
      (lifted v p).val.symm a (v i) = (lifted v p).val.symm b (v i)
    rw [match_bit,match_bit]
  unfold wire
  rw [m,sq_same]

theorem visible_iff (p : Equiv.Perm (BorrowedBit.Bits ι)) (x : ι → ℝ) :
    (∀ g : Perm, (∀ z i, g.val z (u i) = z (u i)) →
      relabel h g (schedule h u p x) = schedule h u p x) ↔ ∀ i, 0 ≤ x i := by
  refine ⟨fun fixed i => ?_,fun pos g e => visible_transport h u u g e p x pos⟩
  obtain ⟨g,V,d,r⟩ := shear_bound h u i
  let f := lifted u p
  have fix (z : World) (j : ι) : (f * g * f⁻¹).val z (u j) = z (u j) := by
    obtain ⟨y,rfl⟩ := f.val.surjective z
    change f.val (g.val (f.val.symm (f.val y))) (u j) = f.val y (u j)
    rw [Equiv.symm_apply_apply]
    unfold f
    rw [lifted_at,lifted_at,show g.val y ∘ u = y ∘ u from funext (d y)]
  let X := (standardFlat h u).read x
  have a : relabel h (f*g*f⁻¹) (relabel h f X) = relabel h f X := fixed _ fix
  rw [← relabel_mul,inv_mul_cancel_right,relabel_mul] at a
  have eq : relabel h g X = X := by
    apply (sq_sep (E) _ _).mp
    refine ((rigid (R := S) ⟨rename f,h.action f⟩).iso (relabel h g X) X).symm.trans ?_
    change sq (E) (relabel h f (relabel h g X)) (relabel h f X) = 0
    rw [a,sq_same]
  obtain ⟨le,b⟩ := r x
  rw [← b]
  exact (congrArg (fun A => cross (E) A V) eq).trans_le le

#print axioms shear_bound
#print axioms visible_transport
#print axioms visible_iff
end
end Graviterra.LossGrid
