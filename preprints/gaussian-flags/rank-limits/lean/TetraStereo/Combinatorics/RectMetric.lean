import TetraStereo.Combinatorics.RectCost
import TetraStereo.Combinatorics.GridMetricSpace

/-! # Transport of squared distances between different rank geometries -/
namespace Graviterra.GridMetric
open Filter MeasureTheory Replication
open scoped Topology
noncomputable section

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M] {R : Rank L} {T : Rank M}
    {ι : Type*} {l : Filter ι} (G : Geometry R) (H : Geometry T)

/-- Convergence of total energy and joint cut ranks transfers squared metric
costs. The stages and limit may have different flag spaces. -/
theorem sq_from_rational {X Y : ι → Flag R} {A B : Flag T}
    (c : ∀ p q : ℚ, Tendsto (fun i => R.r ((X i).cut p ⊓ (Y i).cut q)) l
      (𝓝 (T.r (A.cut p ⊓ B.cut q))))
    (total : Tendsto (fun i => sq G (X i) (origin G) + sq G (Y i) (origin G)) l
      (𝓝 (sq H A (origin H) + sq H B (origin H)))) :
    Tendsto (fun i => sq G (X i) (Y i)) l (𝓝 (sq H A B)) := by
  refine rational_sq_limit ?_ (leftLp H A B) (rightLp H A B)
    (fun i => leftLp G (X i) (Y i)) (fun i => rightLp G (X i) (Y i)) ?_
  · intro p q
    simpa only [joint G _ _ p q, joint H A B p q] using c p q
  · simp only [← energy G _ measurable_fst (xmass G _ _),
      ← energy G _ measurable_snd (ymass G _ _),
      ← energy H _ measurable_fst (xmass H _ _),
      ← energy H _ measurable_snd (ymass H _ _)]
    exact total

/-- Zero-energy perturbations at either end preserve every finite limit. -/
theorem sq_perturb {X Y U V : ι → Flag R} {t : ℝ} (ht : 0 ≤ t)
    (xy : Tendsto (fun i => sq G (X i) (Y i)) l (𝓝 t))
    (xu : Tendsto (fun i => sq G (X i) (U i)) l (𝓝 0))
    (yv : Tendsto (fun i => sq G (Y i) (V i)) l (𝓝 0)) :
    Tendsto (fun i => sq G (U i) (V i)) l (𝓝 t) := by
  have h : Tendsto (fun i => Real.sqrt (sq G (X i) (U i)) + Real.sqrt (sq G (Y i) (V i)))
      l (𝓝 0) := by simpa only [Real.sqrt_zero,zero_add] using xu.sqrt.add yv.sqrt
  have d : Tendsto (fun i => Real.sqrt (sq G (U i) (V i))) l (𝓝 (Real.sqrt t)) := by
    refine xy.sqrt.congr_dist
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => dist_nonneg) ?_)
    letI := metric G
    exact fun i => dist_dist_dist_le (X i) (Y i) (U i) (V i)
  simpa only [Real.sq_sqrt (cost_nonneg _ _ _),Real.sq_sqrt ht] using d.pow 2

private lemma recover_cross (U V : Flag R) :
    (sq G U (origin G) + sq G V (origin G) - sq G U V) / 2 = cross G U V := by
  rw [sq_expansion G U V]
  ring

/-- Recover the cross moment whenever the two marginal energies together
and the squared difference have limits. -/
theorem cross_from_sq {X Y : ι → Flag R} {A B : Flag T}
    (total : Tendsto (fun i => sq G (X i) (origin G) + sq G (Y i) (origin G)) l
      (𝓝 (sq H A (origin H) + sq H B (origin H))))
    (cost : Tendsto (fun i => sq G (X i) (Y i)) l (𝓝 (sq H A B))) :
    Tendsto (fun i => cross G (X i) (Y i)) l (𝓝 (cross H A B)) := by
  simpa only [recover_cross G, recover_cross H] using (total.sub cost).div_const 2

#print axioms sq_from_rational
#print axioms sq_perturb
#print axioms cross_from_sq

end
end Graviterra.GridMetric
