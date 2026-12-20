import TetraStereo.Combinatorics.RectVolume

/-! # Two lower bounds determine a metric limit

Rational tests alone give lower semicontinuity. Apply this separately
to the squared difference and squared sum. Their sum is exactly twice
the total of the marginal second moments. Its convergence rules out any
loss in either bound, without any uniform rate on the tails.
-/
namespace Graviterra.Replication
open Filter MeasureTheory
open scoped Topology
noncomputable section

variable {μ : Measure Plane} [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} {ν : ι → Measure Plane} [∀ i, IsProbabilityMeasure (ν i)]

/-- Transfer two complementary continuous costs if their total is conserved. -/
theorem rational_cost
    (c : ∀ p q : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1 ∧ q ≤ z.2}) l
      (𝓝 (μ.real {z | p ≤ z.1 ∧ q ≤ z.2})))
    {f g : Plane → ℝ} (cf : Continuous f) (cg : Continuous g)
    (pf : ∀ z, 0 ≤ f z) (pg : ∀ z, 0 ≤ g z)
    (uf : Integrable f μ) (ug : Integrable g μ)
    (vf : ∀ i, Integrable f (ν i)) (vg : ∀ i, Integrable g (ν i))
    (total : Tendsto (fun i => (∫ z, f z ∂ν i) + (∫ z, g z ∂ν i)) l
      (𝓝 ((∫ z, f z ∂μ) + (∫ z, g z ∂μ)))) :
    Tendsto (fun i => ∫ z, f z ∂ν i) l (𝓝 (∫ z, f z ∂μ)) := by
  refine tendsto_order.mpr ⟨fun _ h => rational_integral_lower c cf pf uf vf h, ?_⟩
  intro t ht
  let δ := (t - (∫ z, f z ∂μ)) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr ht)
  filter_upwards [rational_integral_lower c cg pg ug vg (sub_lt_self _ hd),
    total.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd))] with i hi hi'
  dsimp only [δ] at hi hi'
  linarith only [hi, hi']

private lemma energy_balance (ρ : Measure Plane) (x : MemLp Prod.fst 2 ρ)
    (y : MemLp Prod.snd 2 ρ) :
    (∫ z, (z.1 - z.2)^2 ∂ρ) + (∫ z, (z.1 + z.2)^2 ∂ρ) =
      2 * ((∫ z, z.1^2 ∂ρ) + (∫ z, z.2^2 ∂ρ)) := by
  erw [← integral_add (x.sub y).integrable_sq (x.add y).integrable_sq,
    ← integral_add x.integrable_sq y.integrable_sq, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Only the *sum* of second moments must converge. No Gaussian,
atomlessness or nondegeneracy hypothesis is needed. -/
theorem rational_sq_limit
    (c : ∀ p q : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1 ∧ q ≤ z.2}) l
      (𝓝 (μ.real {z | p ≤ z.1 ∧ q ≤ z.2})))
    (x : MemLp Prod.fst 2 μ) (y : MemLp Prod.snd 2 μ)
    (u : ∀ i, MemLp Prod.fst 2 (ν i)) (v : ∀ i, MemLp Prod.snd 2 (ν i))
    (energy : Tendsto (fun i => (∫ z, z.1^2 ∂ν i) + (∫ z, z.2^2 ∂ν i)) l
      (𝓝 ((∫ z, z.1^2 ∂μ) + (∫ z, z.2^2 ∂μ)))) :
    Tendsto (fun i => ∫ z, (z.1-z.2)^2 ∂ν i) l (𝓝 (∫ z, (z.1-z.2)^2 ∂μ)) := by
  refine rational_cost (g := fun z => (z.1+z.2)^2) c (by fun_prop) (by fun_prop)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (x.sub y).integrable_sq
    (x.add y).integrable_sq (fun i => ((u i).sub (v i)).integrable_sq)
    (fun i => ((u i).add (v i)).integrable_sq) ?_
  simp only [energy_balance μ x y, fun i => energy_balance (ν i) (u i) (v i)]
  exact energy.const_mul 2

#print axioms rational_cost
#print axioms rational_sq_limit

end
end Graviterra.Replication
