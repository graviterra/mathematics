import TetraStereo.Combinatorics.UniversalMolSpatialParityFlat
import Mathlib.Algebra.Field.Subfield.Basic

/-! # Real field embeddings of spatial assemblies

A real embedding transports every squared distance and every oriented
volume by polynomial evaluation. The rational chart distances are fixed,
as are signed volumes within each chart. The argument places no order
assumption on the embedding, so it does not generally fix signs of
volumes involving sites from different charts.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open HexagonStrip HexagonCage Five

variable {I B J : Type} {E : Subfield ℝ} {p : I → V}

/-- All coordinates of a placement lie in the given subfield. -/
def Defined (E : Subfield ℝ) (p : I → V) : Prop := ∀ i k, p i k ∈ E

noncomputable def conjugate (σ : E →+* ℝ) (hp : Defined E p) (i : I) : V :=
  WithLp.toLp 2 fun k => σ ⟨p i k,hp i k⟩

namespace Defined
variable (hp : Defined E p) (σ τ : E →+* ℝ)

theorem conj_coord (i : I) (k : Fin 3) : conjugate σ hp i k = σ ⟨p i k,hp i k⟩ := rfl

theorem conj_self : conjugate E.subtype hp = p := rfl

theorem conj_eq_iff (i j : I) : conjugate σ hp i = conjugate σ hp j ↔ p i = p j := by
  constructor
  · intro e
    ext k
    have h := congrArg (fun u : V => u k) e
    exact congrArg Subtype.val (σ.injective
      (show σ ⟨p i k,hp i k⟩ = σ ⟨p j k,hp j k⟩ from h))
  intro e
  ext k
  exact congrArg σ (Subtype.ext (congrArg (fun u : V => u k) e))

theorem conj_injective (inj : Function.Injective p) : Function.Injective (conjugate σ hp) :=
  fun i j e => inj ((hp.conj_eq_iff σ i j).mp e)

noncomputable def sq (i j : I) : E :=
  ∑ k : Fin 3, ((⟨p i k,hp i k⟩ : E) - ⟨p j k,hp j k⟩)^2

noncomputable def signed (o i j k : I) : E :=
  let d (x : I) (l : Fin 3) : E := (⟨p x l,hp x l⟩ : E) - ⟨p o l,hp o l⟩
  d i 0 * (d j 1 * d k 2 - d j 2 * d k 1) +
  d i 1 * (d j 2 * d k 0 - d j 0 * d k 2) +
  d i 2 * (d j 0 * d k 1 - d j 1 * d k 0)

theorem conj_sq (i j : I) : ‖conjugate σ hp i - conjugate σ hp j‖^2 = σ (hp.sq i j) := by
  simp [sq,conjugate,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

theorem conj_signed (o i j k : I) :
    volumeAt o (conjugate σ hp) i j k = σ (hp.signed o i j k) := by
  simp [signed,conjugate,volumeAt,det]

theorem sq_val (i j : I) : (hp.sq i j : ℝ) = ‖p i - p j‖^2 :=
  (hp.conj_sq E.subtype i j).symm

theorem signed_val (o i j k : I) :
    (hp.signed o i j k : ℝ) = volumeAt o p i j k :=
  (hp.conj_signed E.subtype o i j k).symm

include hp in
theorem dist_mem (i j : I) : ‖p i - p j‖^2 ∈ E :=
  (hp.sq_val i j) ▸ (hp.sq i j).property

include hp in
theorem vol_mem (o i j k : I) : volumeAt o p i j k ∈ E :=
  (hp.signed_val o i j k) ▸ (hp.signed o i j k).property

theorem conj_dist (i j : I) :
    ‖conjugate σ hp i - conjugate σ hp j‖^2 = σ ⟨‖p i-p j‖^2,hp.dist_mem i j⟩ :=
  (hp.conj_sq σ i j).trans (congrArg σ (Subtype.ext (hp.sq_val i j)))

theorem conj_vol (o i j k : I) :
    volumeAt o (conjugate σ hp) i j k = σ ⟨volumeAt o p i j k,hp.vol_mem o i j k⟩ :=
  (hp.conj_signed σ o i j k).trans (congrArg σ (Subtype.ext (hp.signed_val o i j k)))

theorem conj_dist_rat (i j : I) (r : ℚ) :
    ‖conjugate σ hp i - conjugate σ hp j‖^2 = (r:ℝ) ↔ ‖p i-p j‖^2 = (r:ℝ) := by
  rw [hp.conj_sq,← hp.sq_val,← map_ratCast σ,σ.injective.eq_iff,map_ratCast]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem conj_vol_rat (o i j k : I) (r : ℚ) :
    volumeAt o (conjugate σ hp) i j k = (r:ℝ) ↔ volumeAt o p i j k = (r:ℝ) := by
  rw [hp.conj_signed,← hp.signed_val,← map_ratCast σ,σ.injective.eq_iff,map_ratCast]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem conj_fits_iff (N : Net I B J) : N.Fits (conjugate σ hp) ↔ N.Fits p := by
  constructor <;> intro h b i j hi hj
  · have e := (h b i j hi hj).symm
    rw [Net.point,Net.point,← dQ_cast,hp.conj_dist_rat σ] at e
    rw [Net.point,Net.point,← dQ_cast,e]
  rw [Net.point,Net.point,← dQ_cast,eq_comm,hp.conj_dist_rat σ,dQ_cast]
  exact (h b i j hi hj).symm

theorem conj_fits {N : Net I B J} (fit : N.Fits p) : N.Fits (conjugate σ hp) :=
  (hp.conj_fits_iff σ N).mpr fit

theorem conj_chart_vol {N : Net I B J} (fit : N.Fits p) (b : B) (o i j k : I)
    (ho : N.atSite b o) (hi : N.atSite b i) (hj : N.atSite b j) (hk : N.atSite b k) :
    volumeAt o (conjugate σ hp) i j k = volumeAt o p i j k := by
  obtain ⟨T,s,place,direct,_⟩ := N.oriented_cover fit
  have h : volumeAt o p i j k =
      ((if s b then -N.chartVol b o i j k else N.chartVol b o i j k : ℚ) : ℝ) := by
    rw [volumeAt,← place b i hi,← place b j hj,← place b k hk,← place b o ho,direct]
    cases s b <;> simp [N.chartVol_cast,volumeAt]
  exact ((hp.conj_vol_rat σ o i j k _).mpr h).trans h.symm

theorem conj_proper_iff (o : I) :
    Proper (conjugate σ hp) (conjugate τ hp) ↔
      (∀ i j, σ (hp.sq i j) = τ (hp.sq i j)) ∧
      ∀ i j k, σ (hp.signed o i j k) = τ (hp.signed o i j k) := by
  rw [← sameShape_iff o]
  simp only [SameShape,conj_sq,conj_signed]

assert_kernel_only conj_eq_iff
assert_kernel_only conj_injective
assert_kernel_only conj_sq
assert_kernel_only conj_signed
assert_kernel_only dist_mem
assert_kernel_only vol_mem
assert_kernel_only conj_dist
assert_kernel_only conj_vol
assert_kernel_only conj_dist_rat
assert_kernel_only conj_vol_rat
assert_kernel_only conj_fits_iff
assert_kernel_only conj_fits
assert_kernel_only conj_chart_vol
assert_kernel_only conj_proper_iff
end Defined
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
