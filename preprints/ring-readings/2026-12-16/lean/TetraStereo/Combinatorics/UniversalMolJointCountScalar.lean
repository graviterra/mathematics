import TetraStereo.Combinatorics.UniversalChoiceRange

/-!
# Computing the number of distinct scalar values

A one-variable formula defines either a finite subset of the real
roots of its cut polynomial or a set containing an open interval.
In the finite case, test each possible rank once. Multiplicities and
duplicated inequalities contribute no extra count. An impossible
request has count zero. An infinite set has no natural count.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Cell

variable (f : Formula Unit)

def rankAccept (q : List ℚ) (j : ℕ) : Bool :=
  decideSat [()] (f.and (decodeRoot (q,j)))

def scalarRanks : List ℕ :=
  let q := cutCoeffs f
  (List.range (Energy.cutBound () f)).filter (rankAccept f q)

def scalarCount : Option ℕ :=
  if Choice.wide f then none else some (scalarRanks f).length

theorem rankAccept_iff (q : List ℚ) (j : ℕ) :
    rankAccept f q j = true ↔ ∃ t ∈ ray f, Represents (q,j) t := by
  rw [rankAccept,decideSat_iff _ _ (by simp)]
  constructor
  · rintro ⟨v,h⟩
    have e : v = fun _ => v () := by funext i; cases i; rfl
    rw [e] at h
    exact ⟨_,h.1,(decodeRoot_iff _ _).mp h.2⟩
  rintro ⟨t,h,rep⟩
  exact ⟨fun _ => t,h,(decodeRoot_iff _ _).mpr rep⟩

theorem finite_ray_iff : Choice.wide f = false ↔ (ray f).Finite := by
  constructor
  · intro h
    exact (realRoots (cutCoeffs f)).finite_toSet.subset fun _ ht => Choice.narrow_root h ht
  intro fin
  apply Bool.eq_false_iff.mpr
  intro wide
  obtain ⟨a,b,lt,sub⟩ := (Choice.wide_interval f).mp wide
  exact Set.Ioo_infinite lt (fin.subset sub)

theorem scalarRanks_bijection (fin : (ray f).Finite) :
    Set.BijOn (rootRank (cutCoeffs f)) (ray f) ((scalarRanks f).toFinset : Set ℕ) := by
  have narrow := (finite_ray_iff f).mpr fin
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have hr := Choice.narrow_root narrow ht
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (Choice.rootRank_bound f hr),
        (rankAccept_iff f _ _).mpr ⟨t,ht,hr,rfl⟩⟩)
  · intro t ht s hs eq
    have a : Represents (cutCoeffs f,rootRank (cutCoeffs f) t) t :=
      ⟨Choice.narrow_root narrow ht,rfl⟩
    exact a.unique ⟨Choice.narrow_root narrow hs,eq.symm⟩
  intro j hj
  obtain ⟨t,ht,rep⟩ := (rankAccept_iff f _ j).mp
    (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
  exact ⟨t,ht,rep.2⟩

theorem scalarRanks_size (fin : (ray f).Finite) :
    (scalarRanks f).length = (ray f).ncard := by
  have bij := scalarRanks_bijection f fin
  rw [← bij.injOn.ncard_image,bij.image_eq,Set.ncard_coe_finset]
  exact (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm

theorem scalarCount_some_iff (n : ℕ) :
    scalarCount f = some n ↔ (ray f).Finite ∧ (ray f).ncard = n := by
  by_cases h : (ray f).Finite
  · simp [scalarCount,(finite_ray_iff f).mpr h,scalarRanks_size f h,h]
  have pos := Bool.eq_true_of_not_eq_false (mt (finite_ray_iff f).mp h)
  simp [scalarCount,h,pos]

theorem scalarCount_none_iff : scalarCount f = none ↔ (ray f).Infinite := by
  simp [scalarCount,Set.Infinite,← finite_ray_iff]

assert_kernel_only rankAccept_iff
assert_kernel_only finite_ray_iff
assert_kernel_only scalarRanks_bijection
assert_kernel_only scalarRanks_size
assert_kernel_only scalarCount_some_iff
assert_kernel_only scalarCount_none_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
