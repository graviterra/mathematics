import TetraStereo.Combinatorics.UniversalMolJointRenameFilter
import TetraStereo.Combinatorics.UniversalMolJointPoseField

/-!
# An exact census after a finite group of site permutations

For a finite labelled image, retain the least admissible scalar in
each class. The group need not preserve the observations. A finite
group can never turn an infinite labelled image into a finite one.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage

variable {n : ℕ} (G : Scheme n) (cs : List (Constraint (Fin n)))

theorem covered_iff : Covered G (Realizes cs) ↔ FinitePoses cs := by
  classical
  constructor
  · rintro ⟨s,_,all⟩
    apply (finite_iff cs).mp
    refine (((s.finite_toSet.prod G.moves.toFinset.finite_toSet).image
      (fun x => values (x.1 ∘ x.2)))).subset ?_
    intro v hv
    obtain ⟨p,hp,rfl⟩ := (image_iff cs v).mp hv
    obtain ⟨q,hq,g,hg,pr⟩ := all p hp
    exact ⟨(q,g),⟨hq,List.mem_toFinset.mpr hg⟩,((values_iff _ _).mpr pr).symm⟩
  rintro ⟨s,ok,cover⟩
  refine ⟨s,ok,fun p hp => ?_⟩
  obtain ⟨q,hq,pr⟩ := cover p hp
  exact ⟨q,hq,of_proper G pr⟩

theorem section_finite (fin : FinitePoses cs) : (ray (sectionRow G cs)).Finite := by
  refine (support_finite cs fin).subset ?_
  intro x hx
  obtain ⟨p,hp,rfl⟩ := (section_iff G cs fin x).mp hx
  exact (support_iff cs _).mpr ⟨p,hp.1,rfl⟩

theorem best_exists (fin : FinitePoses cs) (p : Fin n → V) (hp : Realizes cs p) :
    ∃ q, Best G cs q ∧ Related G p q := by
  let s := {t | ∃ q, Realizes cs q ∧ Related G p q ∧ probe cs q = t}
  have sub : s ⊆ ray (support cs) := by
    rintro t ⟨q,hq,_,rfl⟩
    exact (support_iff cs _).mpr ⟨q,hq,rfl⟩
  have ne : s.Nonempty := ⟨_,p,hp,Related.refl G p,rfl⟩
  obtain ⟨_,⟨q,hq,rel,rfl⟩,least⟩ := ((support_finite cs fin).subset sub).isCompact.exists_isLeast ne
  exact ⟨q,⟨hq,fun r hr k => least ⟨r,hr,rel.trans k,rfl⟩⟩,rel⟩

theorem best_eq {p q : Fin n → V} (hp : Best G cs p) (hq : Best G cs q)
    (h : Related G p q) : probe cs p = probe cs q :=
  le_antisymm (hp.2 q hq.1 h) (hq.2 p hp.1 h.symm)

def census : Option ℕ :=
  match spread cs with
  | some _ => none
  | none => Sheets.scalarCount (sectionRow G cs)

theorem census_none : census G cs = none ↔ ¬ Covered G (Realizes cs) := by
  rw [covered_iff,census]
  cases h : spread cs with
  | some ij => simp [← spread_none_iff,h]
  | none =>
    have fin := (spread_none_iff cs).mp h
    simp only [Sheets.scalarCount_none_iff,Set.Infinite,section_finite G cs fin,fin]

theorem census_exact (k : ℕ) :
    census G cs = some k ↔ Representatives G k (Realizes cs) := by
  by_cases fin : FinitePoses cs
  · rw [census,(spread_none_iff cs).mpr fin]
    change Sheets.scalarCount _ = _ ↔ _
    rw [Sheets.scalarCount_some_iff,and_iff_right (section_finite G cs fin)]
    constructor
    · intro sz
      letI := (section_finite G cs fin).fintype
      have card : Fintype.card (ray (sectionRow G cs)) = k := by
        rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,sz]
      let e := (Fintype.equivFinOfCardEq card).symm
      choose p ok eq using fun i : Fin k => (section_iff G cs fin _).mp (e i).property
      refine ⟨p,fun i => (ok i).1,?_,?_⟩
      · intro i j rel
        apply e.injective
        exact Subtype.ext ((eq i).symm.trans ((best_eq G cs (ok i) (ok j) rel).trans (eq j)))
      intro q hq
      obtain ⟨r,hr,rel⟩ := best_exists G cs fin q hq
      obtain ⟨i,hi⟩ := e.surjective ⟨probe cs r,(section_iff G cs fin _).mpr ⟨r,hr,rfl⟩⟩
      refine ⟨i,rel.trans (of_proper G ((same_probe_iff cs fin hr.1 (ok i).1).mp ?_))⟩
      exact ((eq i).trans (congrArg Subtype.val hi)).symm
    rintro ⟨p,ok,sep,cover⟩
    choose q good rel using fun i => best_exists G cs fin (p i) (ok i)
    have inj : Function.Injective (fun i => probe cs (q i)) := by
      intro i j e
      exact sep i j ((rel i).trans ((of_proper G ((same_probe_iff cs fin
        (good i).1 (good j).1).mp e)).trans (rel j).symm))
    have ran : ray (sectionRow G cs) = Set.range (fun i => probe cs (q i)) := by
      ext x
      change (sectionRow G cs).Holds _ ↔ _
      rw [section_iff G cs fin]
      constructor
      · rintro ⟨r,hr,rfl⟩
        obtain ⟨i,h⟩ := cover r hr.1
        exact ⟨i,best_eq G cs (good i) hr (h.trans (rel i)).symm⟩
      rintro ⟨i,rfl⟩
      exact ⟨_,good i,rfl⟩
    rw [ran,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
  have no := mt (covered_iff G cs).mp fin
  rw [(census_none G cs).mpr no]
  exact iff_of_false (by simp) (fun h => no (Representatives.covered G h))

theorem census_one : census G cs = some 1 ↔
    (∃ p, Realizes cs p) ∧ ∀ p q, Realizes cs p → Realizes cs q → Related G p q := by
  rw [census_exact]
  constructor
  · rintro ⟨a,ok,_,all⟩
    refine ⟨⟨a 0,ok 0⟩,fun p q hp hq => ?_⟩
    obtain ⟨i,e⟩ := all p hp
    obtain ⟨j,f⟩ := all q hq
    rw [Subsingleton.elim i j] at e
    exact e.trans f.symm
  rintro ⟨⟨p,hp⟩,all⟩
  exact ⟨fun _ => p,fun _ => hp,fun i j _ => Subsingleton.elim i j,
    fun q hq => ⟨0,all q p hq hp⟩⟩

assert_kernel_only covered_iff
assert_kernel_only section_finite
assert_kernel_only best_exists
assert_kernel_only best_eq
assert_kernel_only census_none
assert_kernel_only census_exact
assert_kernel_only census_one
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
