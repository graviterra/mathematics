import TetraStereo.Combinatorics.UniversalMolJointRenameReps
import TetraStereo.Combinatorics.UniversalMolJointCountPose

/-!
# Exact division of a labelled count under a free action

For an arbitrary list of constraints, count each permitted permutation
once. Two hypotheses justify division. Every permutation preserves valid
poses and distinct permutations of a valid pose are never related by a
proper rigid motion. The second hypothesis concerns the geometry, beyond
the fact that a permutation changes the names of sites.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Division
open HexagonStrip HexagonCage

variable {n : ℕ} (G : Scheme n) (cs : List (Constraint (Fin n)))

def size := G.moves.toFinset.card

theorem size_pos : 0 < size G :=
  Finset.card_pos.mpr ⟨id,List.mem_toFinset.mpr G.identity⟩

def Stable : Prop :=
  ∀ p, Realizes cs p → ∀ g ∈ G.moves, Realizes cs (p ∘ g)

def Free : Prop :=
  ∀ p, Realizes cs p → ∀ g ∈ G.moves, ∀ h ∈ G.moves, Proper (p ∘ g) (p ∘ h) → g = h

/-- Any finite labelled census gives a finite census modulo the scheme.
This fact holds even if neither hypothesis for division holds. -/
theorem project {m : ℕ} (h : Pose.count cs = some m) :
    ∃ k, Representatives G k (Realizes cs) := by
  classical
  obtain ⟨p,hp,_,all⟩ := (count_exact _ _).mp h
  let S : Setoid (Fin m) := {
    r := fun i j => Related G (p i) (p j)
    iseqv := ⟨fun _ => Related.refl _ _,fun h => h.symm,fun h k => h.trans k⟩ }
  letI := Fintype.ofFinite (Quotient S)
  let e := (Fintype.equivFin (Quotient S)).symm
  refine ⟨_,fun i => p (e i).out,fun _ => hp _,?_,?_⟩
  · intro i j rel
    apply e.injective
    exact (Quotient.out_eq (e i)).symm.trans
      ((Quotient.sound (s := S) rel).trans (Quotient.out_eq (e j)))
  intro q hq
  obtain ⟨i,pr⟩ := all q hq
  refine ⟨e.symm (Quotient.mk S i),(of_proper G pr).trans ?_⟩
  simp only [e.apply_symm_apply]
  exact Quotient.exact (s := S) (Quotient.out_eq (Quotient.mk S i)).symm

variable {G cs} {k : ℕ}

theorem expand (stable : Stable G cs) (free : Free G cs)
    (h : Representatives G k (Realizes cs)) :
    Pose.count cs = some (k * size G) := by
  obtain ⟨p,hp,sep,all⟩ := h
  let M := G.moves.toFinset
  have card : Fintype.card (Fin k × ↥M) = k * size G := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    rfl
  let e := (Fintype.equivFinOfCardEq card).symm
  have mem (g : ↥M) : g.val ∈ G.moves := List.mem_toFinset.mp g.property
  apply (count_exact _ _).mpr
  refine ⟨fun i => p (e i).1 ∘ (e i).2.val,fun i => stable _ (hp _) _ (mem _),?_,?_⟩
  · intro i j pr
    apply e.injective
    dsimp only at pr
    generalize e i = a, e j = b at pr ⊢
    rcases a with ⟨r,g⟩
    rcases b with ⟨s,t⟩
    change Proper (p r ∘ g.val) (p s ∘ t.val) at pr
    have link (l : Fin k) (u : ↥M) : Related G (p l ∘ u.val) (p l) :=
      ⟨u.val,mem u,(values_iff _ _).mp rfl⟩
    have rs := sep r s ((link r g).symm.trans ((of_proper G pr).trans (link s t)))
    subst s
    exact Prod.ext rfl (Subtype.ext (free _ (hp r) _ (mem g) _ (mem t) pr))
  intro q hq
  obtain ⟨i,g,hg,pr⟩ := all q hq
  refine ⟨e.symm (i,⟨g,List.mem_toFinset.mpr hg⟩),?_⟩
  simp only [e.apply_symm_apply]
  exact pr

theorem exact_division (stable : Stable G cs) (free : Free G cs) (k : ℕ) :
    Representatives G k (Realizes cs) ↔ Pose.count cs = some (k * size G) := by
  refine ⟨expand stable free,fun h => ?_⟩
  obtain ⟨j,r⟩ := project G cs h
  have eq : j = k := Nat.eq_of_mul_eq_mul_right (size_pos G)
    (Option.some.inj ((expand stable free r).symm.trans h))
  exact eq ▸ r

def shortcut (G : Scheme n) (cs : List (Constraint (Fin n))) :=
  (Pose.count cs).map (· / size G)

theorem shortcut_exact (stable : Stable G cs) (free : Free G cs) (k : ℕ) :
    shortcut G cs = some k ↔ Representatives G k (Realizes cs) := by
  unfold shortcut
  constructor
  · intro h
    cases eq : Pose.count cs with
    | none => rw [eq] at h; contradiction
    | some m =>
      obtain ⟨j,r⟩ := project G cs eq
      rw [expand stable free r,Option.map_some,Nat.mul_div_cancel _ (size_pos G)] at h
      exact Option.some.inj h ▸ r
  intro r
  rw [expand stable free r,Option.map_some,Nat.mul_div_cancel _ (size_pos G)]

assert_kernel_only size_pos
assert_kernel_only project
assert_kernel_only expand
assert_kernel_only exact_division
assert_kernel_only shortcut_exact

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Division
