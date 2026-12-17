import TetraStereo.Combinatorics.UniversalMolJointCount
import TetraStereo.Combinatorics.UniversalMolJointPose

/-!
# Counting labelled poses up to proper rigid motion

An answer `some k` is equivalent to existence of a complete family of
`k` valid poses, pairwise inequivalent by proper rigid motion. Thus
`some 0` means infeasibility. The result `none` means infinitely many
orbits and comes with an interval in a single observable.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal HexagonStrip HexagonCage

variable {n : ℕ} (cs : List (Constraint (Fin n)))

def count : Option ℕ :=
  Sheets.imageCount (coordinates (List.finRange n)) (query cs) feature (labels n)

theorem count_some_iff (k : ℕ) :
    count cs = some k ↔ (image cs).Finite ∧ (image cs).ncard = k :=
  Sheets.imageCount_some_iff _ _ _ _ (covers_coordinates _ List.mem_finRange) (labels_full n) k

theorem count_none_iff : count cs = none ↔ ¬ FinitePoses cs := by
  rw [← finite_iff]
  exact Sheets.imageCount_none_iff _ _ _ _ (covers_coordinates _ List.mem_finRange) (labels_full n)

theorem count_exact (k : ℕ) :
    count cs = some k ↔ ∃ p : Fin k → Fin n → V,
      (∀ i, Realizes cs (p i)) ∧
      (∀ i j, Proper (p i) (p j) → i = j) ∧
      ∀ q, Realizes cs q → ∃ i, Proper q (p i) := by
  rw [count_some_iff]
  constructor
  · rintro ⟨fin,sz⟩
    letI := fin.fintype
    have card : Fintype.card (image cs) = k := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,sz]
    let e := (Fintype.equivFinOfCardEq card).symm
    choose p ok eq using fun i : Fin k => (image_iff cs _).mp (e i).property
    refine ⟨p,ok,?_,?_⟩
    · intro i j pr
      apply e.injective
      exact Subtype.ext ((eq i).trans (((values_iff _ _).mpr pr).trans (eq j).symm))
    intro q hq
    obtain ⟨i,hi⟩ := e.surjective ⟨values q,(image_iff cs _).mpr ⟨q,hq,rfl⟩⟩
    refine ⟨i,(values_iff _ _).mp ?_⟩
    exact (congrArg Subtype.val hi).symm.trans (eq i)
  rintro ⟨p,ok,sep,cover⟩
  have inj : Function.Injective (fun i => values (p i)) :=
    fun i j eq => sep i j ((values_iff _ _).mp eq)
  have ran : image cs = Set.range (fun i => values (p i)) := by
    ext v
    rw [image_iff]
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨i,pr⟩ := cover q hq
      exact ⟨i,((values_iff _ _).mpr pr).symm⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,ok i,rfl⟩
  rw [ran,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
  exact ⟨Set.finite_range _,rfl⟩

theorem count_zero_iff : count cs = some 0 ↔ ¬ ∃ p, Realizes cs p := by
  rw [count_exact]
  constructor
  · rintro ⟨_,_,_,cover⟩ ⟨p,hp⟩
    obtain ⟨i,_⟩ := cover p hp
    exact Fin.elim0 i
  intro h
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun p hp => (h ⟨p,hp⟩).elim⟩

theorem count_none_iff_interval : count cs = none ↔
    ∃ j : Feature n, ∃ a b : ℝ, a < b ∧
      ∀ t ∈ Set.Ioo a b, ∃ p, Realizes cs p ∧ t = values p j := by
  rw [count,Sheets.imageCount_none_iff_interval _ _ _ _
    (covers_coordinates _ List.mem_finRange) (labels_full n)]
  constructor
  · rintro ⟨j,a,b,lt,all⟩
    refine ⟨j,a,b,lt,fun t ht => ?_⟩
    obtain ⟨ρ,ok,rfl⟩ := all t ht
    exact ⟨decode ρ,(compile_iff _ cs _ List.mem_finRange).mp ok,feature_eval ρ j⟩
  rintro ⟨j,a,b,lt,all⟩
  refine ⟨j,a,b,lt,fun t ht => ?_⟩
  obtain ⟨p,ok,rfl⟩ := all t ht
  exact ⟨encode p,encoded cs ok,by rw [feature_eval,decode_encode]⟩

assert_kernel_only count_some_iff
assert_kernel_only count_none_iff
assert_kernel_only count_exact
assert_kernel_only count_zero_iff
assert_kernel_only count_none_iff_interval

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
