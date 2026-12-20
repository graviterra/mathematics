import TetraStereo.Combinatorics.PassageFormula

/-! # The simultaneous construction for arbitrary bounded readings

No ordinary limiting variance is needed. Boundedness is per column.
The chosen representative lies on the limit sphere. Its exact distance
from the unmodified input equals the absolute radial discrepancy.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section
open SignedOrbit
structure Family {S : SignedSelection.Rules} (h : SignedSelection.Output S) (ι : Type) where
  value : ℕ → ι → Flag (termRank S)
  mem : ∀ k i, value k i ∈ generatedHull h
  bound : ∀ i, ∃ C : ℝ, ∀ᶠ k in along, radius (value k i) ≤ C

namespace Family
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Family h ι)
local notation "E" => realized S

theorem radius_exists (i : ι) : ∃ r : ℝ, 0 ≤ r ∧
    Tendsto (fun k => radius (X.value k i)) along (𝓝 r) := by
  obtain ⟨C,u⟩ := X.bound i
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have b : Set.Icc (0:ℝ) C ∈ Ultrafilter.map (fun k => radius (X.value k i)) F :=
    Ultrafilter.mem_map.mpr (u.mono fun k e => ⟨radius_nonneg _,e⟩)
  obtain ⟨r,m,l⟩ := isCompact_Icc.ultrafilter_le_nhds' _ b
  exact ⟨r,m.1,l⟩

def length (i : ι) := (X.radius_exists i).choose
lemma nonneg (i : ι) : 0 ≤ X.length i := (X.radius_exists i).choose_spec.1
lemma tends (i : ι) : Tendsto (fun k => radius (X.value k i)) along (𝓝 (X.length i)) :=
  (X.radius_exists i).choose_spec.2

def axis (k : ℕ) (i : ι) := if 0 < radius (X.value k i) then direction (X.value k i)
  else primitiveFlag h (mark 0 true 0)

lemma unit (k : ℕ) (i : ι) : sq (E) (X.axis k i) (origin (E)) = 1 := by
  unfold axis
  split
  next a => exact direction_unit a
  exact (gaussianEnergy (E) _ (normal_primitive h _)).trans NNReal.coe_one

lemma unit_mem (k : ℕ) (i : ι) : X.axis k i ∈ generatedHull h := by
  unfold axis
  split
  · exact hullScale (X.mem k i) (inv_nonneg.mpr (radius_nonneg _))
  exact (Generated.basic _).mem_hull

lemma restore (k : ℕ) (i : ι) : scale (E) (radius (X.value k i)) (X.axis k i) = X.value k i := by
  unfold axis
  split
  · exact radial_restore _
  next e =>
    have z := le_antisymm (not_lt.mp e) (radius_nonneg (X.value k i))
    rw [z,scale,dif_neg (lt_irrefl _)]
    exact ((radius_zero _).mp z).symm

def fixed (k : ℕ) (i : ι) := scale (E) (X.length i) (X.axis k i)

lemma energy (k : ℕ) (i : ι) : sq (E) (X.fixed k i) (origin (E)) = X.length i ^ 2 := by
  rw [fixed,radial _ _ _ _ (X.nonneg i),sq_same,X.unit]
  ring

lemma discrepancy (k : ℕ) (i : ι) :
    sq (E) (X.fixed k i) (X.value k i) = (X.length i - radius (X.value k i))^2 := by
  calc
    _ = sq (E) (X.fixed k i) (scale (E) (radius (X.value k i)) (X.axis k i)) :=
      congrArg (sq (E) (X.fixed k i)) (X.restore k i).symm
    _ = _ := by
      rw [fixed,polar_scaled (X.unit k i) (X.unit k i) (X.nonneg i) (radius_nonneg _),
        sq_same,mul_zero,add_zero]

lemma almost (i : ι) : Tendsto (fun k => sq (E) (X.fixed k i) (X.value k i)) along (𝓝 0) := by
  simp only [X.discrepancy]
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using ((X.tends i).const_sub (X.length i)).pow 2

def series : Series h ι where
  value := X.fixed
  mem k i := hullScale (X.unit_mem k i) (X.nonneg i)
  var i := ⟨X.length i ^ 2,sq_nonneg _⟩
  conv i := by simp only [X.energy]; exact tendsto_const_nhds

#print axioms radius_exists
#print axioms unit
#print axioms restore
#print axioms energy
#print axioms discrepancy
#print axioms almost
#print axioms series
end Family
end
end Graviterra.Passage
