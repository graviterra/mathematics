import TetraStereo.Combinatorics.UniversalMolJointRenameExamplesFree
import TetraStereo.Combinatorics.UniversalMolJointMotion

/-!
# Two independent reasons why division by group order can fail

Let N count valid labelled poses up to proper motion. Close the set under
every permitted relabelling, including ones that violate a constraint.
Let S count the resulting labelled poses. For k classes modulo relabelling
and d distinct allowed permutations the sharp inequalities are

  N ≤ S ≤ k * d.

Equality on the left means every move preserves the constraints on every
valid pose. Equality on the right means no two moves give congruent
placements of any valid pose. Each test is independent of the other.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Division
open HexagonStrip HexagonCage

variable {n : ℕ} (G : Scheme n) (cs : List (Constraint (Fin n)))

def saturation : Set (Feature n → ℝ) :=
  {v | ∃ p, Realizes cs p ∧ ∃ g ∈ G.moves, v = values (p ∘ g)}

theorem subset_saturation : image cs ⊆ saturation G cs := by
  intro v hv
  obtain ⟨p,hp,e⟩ := (image_iff _ _).mp hv
  exact ⟨p,hp,id,G.identity,e⟩

theorem saturated_iff : image cs = saturation G cs ↔ Stable G cs := by
  constructor
  · intro e p hp g hg
    have h : values (p ∘ g) ∈ image cs := e.symm ▸
      (show values (p ∘ g) ∈ saturation G cs from ⟨p,hp,g,hg,rfl⟩)
    obtain ⟨q,hq,eq⟩ := (image_iff _ _).mp h
    exact (Axis.transport_pose ((values_iff _ _).mp eq) cs).mpr hq
  intro stable
  apply Set.Subset.antisymm (subset_saturation _ _)
  rintro _ ⟨p,hp,g,hg,rfl⟩
  exact (image_iff _ _).mpr ⟨_,stable p hp g hg,rfl⟩

variable {G cs} {k : ℕ}

theorem sharp (reps : Representatives G k (Realizes cs)) :
    (saturation G cs).Finite ∧
    Pose.count cs = some (image cs).ncard ∧
    (image cs).ncard ≤ (saturation G cs).ncard ∧
    (saturation G cs).ncard ≤ k * size G ∧
    ((image cs).ncard = (saturation G cs).ncard ↔ Stable G cs) ∧
    ((saturation G cs).ncard = k * size G ↔ Free G cs) := by
  obtain ⟨p,hp,sep,all⟩ := reps
  let M := G.moves.toFinset
  let D := Fin k × ↥M
  let f : D → Feature n → ℝ := fun x => values (p x.1 ∘ x.2.val)
  have mem (g : ↥M) : g.val ∈ G.moves := List.mem_toFinset.mp g.property
  have ran : saturation G cs = f '' Set.univ := by
    ext v
    constructor
    · rintro ⟨q,hq,g,hg,rfl⟩
      obtain ⟨i,t,ht,pr⟩ := all q hq
      exact ⟨(i,⟨_,List.mem_toFinset.mpr (G.comp ht hg)⟩),Set.mem_univ _,
        ((values_iff _ _).mpr (proper_comp pr g)).symm⟩
    rintro ⟨⟨i,g⟩,_,rfl⟩
    exact ⟨_,hp i,_,mem g,rfl⟩
  have finite : (saturation G cs).Finite := ran.symm ▸ (Set.finite_univ.image f)
  have sub := subset_saturation G cs
  have card : (Set.univ : Set D).ncard = k * size G := by
    rw [Set.ncard_univ,Nat.card_eq_fintype_card]
    change Fintype.card (Fin k × ↥M) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    rfl
  refine ⟨finite,(count_some_iff _ _).mpr ⟨finite.subset sub,rfl⟩,Set.ncard_le_ncard sub finite,
    ?_,?_,?_⟩
  · rw [ran,← card]
    exact Set.ncard_image_le
  · rw [← saturated_iff]
    exact ⟨fun h => Set.eq_of_subset_of_ncard_le sub h.ge finite,fun e => congrArg Set.ncard e⟩
  rw [ran,← card,Set.ncard_image_iff,Set.injOn_univ]
  constructor
  · intro inj q hq g hg h hh pr
    obtain ⟨i,t,ht,fit⟩ := all q hq
    let a : D := (i,⟨_,List.mem_toFinset.mpr (G.comp ht hg)⟩)
    let b : D := (i,⟨_,List.mem_toFinset.mpr (G.comp ht hh)⟩)
    have e : f a = f b := ((values_iff _ _).mpr (proper_comp fit g)).symm.trans
      (((values_iff _ _).mpr pr).trans ((values_iff _ _).mpr (proper_comp fit h)))
    have comp : t ∘ g = t ∘ h := congrArg (fun x : D => x.2.val) (inj e)
    exact funext fun j => (G.bijective ht).1 (congrFun comp j)
  rintro free ⟨i,g⟩ ⟨j,h⟩ eq
  have pr := (values_iff (p i ∘ g.val) (p j ∘ h.val)).mp eq
  have link (l : Fin k) (u : ↥M) : Related G (p l ∘ u.val) (p l) :=
    ⟨_,mem u,(values_iff _ _).mp rfl⟩
  have ij := sep i j ((link i g).symm.trans ((of_proper G pr).trans (link j h)))
  subst j
  exact Prod.ext rfl (Subtype.ext (free _ (hp i) _ (mem g) _ (mem h) pr))

theorem division_iff (reps : Representatives G k (Realizes cs)) :
    Pose.count cs = some (k * size G) ↔ Stable G cs ∧ Free G cs := by
  obtain ⟨_,count,low,high,left,right⟩ := sharp reps
  rw [count,Option.some.injEq,← left,← right]
  omega

assert_kernel_only subset_saturation
assert_kernel_only saturated_iff
assert_kernel_only sharp
assert_kernel_only division_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Division
