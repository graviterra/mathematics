import TetraStereo.Combinatorics.SlotFlat
import TetraStereo.Combinatorics.SlotDegree

/-! # Incident patterns in a low-dimensional span of exposing forms

The set of supports incident at a vertex is closed under linear span of
their forms. At total rank at most four, every proper pattern has rank
at most three. Three shared supports then force identical proper patterns
by independence of every triple.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {f : Finset (Fin n) → Form5}
  {i j : Fin n} {F : Finset (Fin n)} {S T : Finset (Finset (Fin n))}

noncomputable def normalSpan (f : Finset (Fin n) → Form5) (S : Finset (Finset (Fin n))) :=
  Submodule.span ℚ (f '' (S : Set (Finset (Fin n))))

noncomputable def normalRank (f : Finset (Fin n) → Form5) (S : Finset (Finset (Fin n))) :=
  Module.finrank ℚ (normalSpan f S)

noncomputable def normalCommon (b : Fin 5 → Row (Fin n)) :=
  univ.filter fun i => incident b i = nontrivialPeaks b

structure NormalRules (b : Fin 5 → Row (Fin n)) (f : Finset (Fin n) → Form5) : Prop where
  van : ∀ F ∈ nontrivialPeaks b, ∀ i, valueAt (fun l => b l i) (f F) = 0 ↔ i ∈ F
  ind : ∀ F ∈ nontrivialPeaks b, ∀ G ∈ nontrivialPeaks b, ∀ H ∈ nontrivialPeaks b,
    F ≠ G → F ≠ H → G ≠ H → LinearIndependent ℚ ![f F,f G,f H]

theorem normalSpan_mem (f : Finset (Fin n) → Form5) (hF : F ∈ S) : f F ∈ normalSpan f S :=
  Submodule.subset_span ⟨F,hF,rfl⟩

theorem normalSpan_mono (f : Finset (Fin n) → Form5) (sub : S ⊆ T) :
    normalSpan f S ≤ normalSpan f T :=
  Submodule.span_mono (Set.image_mono (show (S : Set (Finset (Fin n))) ⊆ (T : Set (Finset (Fin n))) from sub))

theorem incident_sub (b : Fin 5 → Row (Fin n)) (i : Fin n) : incident b i ⊆ nontrivialPeaks b :=
  filter_subset _ _

@[simp] theorem mem_normalCommon : i ∈ normalCommon b ↔ incident b i = nontrivialPeaks b := by
  simp [normalCommon]

namespace NormalRules
variable (rules : NormalRules b f)
include rules

theorem vanishes {g : Form5} (h : g ∈ normalSpan f (incident b i)) :
    valueAt (fun l => b l i) g = 0 := by
  apply LinearMap.mem_ker.mp
  suffices normalSpan f (incident b i) ≤ LinearMap.ker (valueAt (fun l => b l i)) from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨U,hU,rfl⟩
  change U ∈ incident b i at hU
  obtain ⟨mem,hit⟩ := mem_incident.mp hU
  exact LinearMap.mem_ker.mpr ((rules.van U mem i).mpr hit)

theorem closed (ss : S ⊆ nontrivialPeaks b)
    (le : normalSpan f S ≤ normalSpan f (incident b i)) : S ⊆ incident b i := by
  intro U hU
  exact mem_incident.mpr ⟨ss hU,(rules.van U (ss hU) i).mp
    (rules.vanishes (le (normalSpan_mem f hU)))⟩

theorem rank_three (ss : S ⊆ nontrivialPeaks b) (big : 3 ≤ S.card) : 3 ≤ normalRank f S := by
  obtain ⟨D,sub,three⟩ := exists_subset_card_eq big
  obtain ⟨U,V,W,uv,uw,vw,rfl⟩ := card_eq_three.mp three
  have u : U ∈ S := sub (by simp)
  have v : V ∈ S := sub (by simp)
  have w : W ∈ S := sub (by simp)
  exact three_normals_rank (rules.ind U (ss u) V (ss v) W (ss w) uv uw vw)
    (normalSpan_mem f u) (normalSpan_mem f v) (normalSpan_mem f w)

theorem large (big : 3 ≤ (nontrivialPeaks b).card) : 3 ≤ normalRank f (nontrivialPeaks b) :=
  rules.rank_three (Finset.Subset.refl _) big

theorem rank_lt (ne : incident b i ≠ nontrivialPeaks b) :
    normalRank f (incident b i) < normalRank f (nontrivialPeaks b) := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge (normalSpan_mono _ (incident_sub b i))
  exact fun h => ne (Subset.antisymm (incident_sub b i) (rules.closed (Finset.Subset.refl _) h))

theorem noncommon (low : normalRank f (nontrivialPeaks b) ≤ 4)
    (ne : incident b i ≠ nontrivialPeaks b) : normalRank f (incident b i) ≤ 3 := by
  have := rules.rank_lt ne
  omega

theorem overlap_of_small (li : normalRank f (incident b i) ≤ 3)
    (lj : normalRank f (incident b j) ≤ 3) (ne : incident b i ≠ incident b j) :
    (incident b i ∩ incident b j).card ≤ 2 := by
  by_contra! big
  have le := rules.rank_three (inter_subset_left.trans (incident_sub b i)) big
  have si : normalSpan f (incident b i ∩ incident b j) = normalSpan f (incident b i) :=
    Submodule.eq_of_le_of_finrank_le (normalSpan_mono _ inter_subset_left) (li.trans le)
  have sj : normalSpan f (incident b i ∩ incident b j) = normalSpan f (incident b j) :=
    Submodule.eq_of_le_of_finrank_le (normalSpan_mono _ inter_subset_right) (lj.trans le)
  have e := si.symm.trans sj
  exact ne (Subset.antisymm (rules.closed (incident_sub b i) e.le)
    (rules.closed (incident_sub b j) e.ge))

theorem overlap (low : normalRank f (nontrivialPeaks b) ≤ 4)
    (ni : incident b i ≠ nontrivialPeaks b) (nj : incident b j ≠ nontrivialPeaks b)
    (ne : incident b i ≠ incident b j) : (incident b i ∩ incident b j).card ≤ 2 :=
  rules.overlap_of_small (rules.noncommon low ni) (rules.noncommon low nj) ne

end NormalRules

assert_kernel_only NormalRules.closed
assert_kernel_only NormalRules.large
assert_kernel_only NormalRules.noncommon
assert_kernel_only NormalRules.overlap
#print axioms Zakharov.Lattice.NormalRules.overlap
end Zakharov.Lattice
