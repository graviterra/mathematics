import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeTriple

/-!
# One competitor realizes the entire ambiguity subspace

Tripling all resonant frequencies, one orthogonal coordinate at a time,
keeps the sampled phase maps and therefore the actual travel relation.
The difference of the forces is a symmetric positive semidefinite linear
map whose range is the whole space of silent kicks.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

theorem phase_travel (hc : Complete F) (hg : Complete G)
    (hf : ContDiff ℝ 1 F) (hd : ContDiff ℝ 1 G)
    (he : ∀ t ∈ L, hc.atTime t = hg.atTime t) : travel F L = travel G L := by
  rw [← hc.table hf,← hg.table hd]
  have eq : (hc.trials L).finish = (hg.trials L).finish := funext fun p =>
    congrArg Prod.fst (congrFun (he p.1.val p.1.property) p.2)
  have same : hc.trials L = hg.trials L := by
    unfold Complete.trials at *
    simp only at eq
    rw [eq]
  rw [same]

variable {P : Submodule ℝ X} {n : ℕ} (B : OrthonormalBasis (Fin n) ℝ P) (k : Fin n → ℝ)

theorem simultaneous (hc : Complete F) (hf : ContDiff ℝ 1 F) (hu : Work F U)
    (hr : ∀ i, Axis F (B i : X) (k i))
    (ht : ∀ i, ∀ t ∈ L, Real.sin (k i*t) = 0) (s : Finset (Fin n)) :
    ∃ (G : X → X) (V : X → ℝ) (hg : Complete G), Work G V ∧ ContDiff ℝ 1 G ∧
      (∀ x, F x - G x = (∑ i ∈ s, extra (B i : X) (k i)) x) ∧
      (∀ i ∉ s, Axis G (B i : X) (k i)) ∧ ∀ t ∈ L, hc.atTime t = hg.atTime t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨F,U,hc,hu,hf,by simp,fun i _ => hr i,fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨G,V,hg,hv,hd,he,ha,hm⟩ := ih
    have axis := ha i hi
    refine ⟨_,_,axis.triple_complete hg,triple_work hv,triple_regular hd,?_,?_,?_⟩
    · intro x
      rw [Finset.sum_insert hi,ContinuousLinearMap.add_apply,← he,triple]
      abel
    · intro j hj
      obtain ⟨hne,hjs⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
      exact (ha j hjs).preserve (B.inner_eq_zero hne)
    · intro t h
      exact (hm t h).trans (axis.triple_phase hg hd (ht i t h))

def added : X →L[ℝ] X := ∑ i, extra (B i : X) (k i)

theorem added_apply (x : X) : added B k x =
    ∑ i, (8*k i^2*⟪(B i : X),x⟫_ℝ) • (B i : X) := by
  rw [added,ContinuousLinearMap.sum_apply]
  rfl

theorem added_symmetric : (added B k).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪added B k x,y⟫_ℝ = ⟪x,added B k y⟫_ℝ
  rw [added_apply,added_apply,sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm x (B i : X)]
  ring

theorem added_nonneg (x : X) : 0 ≤ ⟪added B k x,x⟫_ℝ := by
  rw [added_apply,sum_inner]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [real_inner_smul_left,mul_assoc,← sq]
  positivity

theorem added_eigen (i : Fin n) : added B k (B i : X) = (8*k i^2) • (B i : X) := by
  rw [added_apply,Finset.sum_eq_single i]
  · have e : ⟪(B i : X),(B i : X)⟫_ℝ = 1 := B.inner_eq_one i
    rw [e,mul_one]
  · intro j _ hne
    have e : ⟪(B j : X),(B i : X)⟫_ℝ = 0 := B.inner_eq_zero hne
    rw [e,mul_zero,zero_smul]
  · simp

theorem added_range (hk : ∀ i, 0 < k i) : LinearMap.range (added B k).toLinearMap = P := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change added B k x ∈ P
    rw [added_apply]
    exact Submodule.sum_mem _ fun i _ => P.smul_mem _ (B i).property
  · intro x hx
    let y : P := ⟨x,hx⟩
    have he : ∑ i, ⟪B i,y⟫_ℝ • (B i : X) = x := by
      simpa only [map_sum,map_smul] using congrArg P.subtype (B.sum_repr' y)
    rw [← he]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine ⟨(8*k i^2)⁻¹ • (B i : X),?_⟩
    have kn := (hk i).ne'
    change added B k _ = (B i : X)
    rw [map_smul,added_eigen,inv_smul_smul₀ (by positivity)]

variable [FiniteDimensional ℝ X]

/-- An explicit sufficient condition for every surviving kick to be an
actual force difference. The same competitor works for all kicks. -/
theorem realize (ha : A.toLinearMap.IsSymmetric) (hl : h ∈ L) (hn : h ≠ 0)
    (hc : Complete F) (hf : ContDiff ℝ 1 F) (hu : Work F U)
    (axes : ∀ d k, Resonance A T L d k → Axis F d k) :
    ∃ (G : X → X) (V : X → ℝ) (hg : Complete G) (D : X →L[ℝ] X),
      Work G V ∧ ContDiff ℝ 1 G ∧ D.toLinearMap.IsSymmetric ∧
      (∀ x, 0 ≤ ⟪D x,x⟫_ℝ) ∧ (∀ x, F x - G x = D x) ∧
      LinearMap.range D.toLinearMap = quiet A T L ∧
      (∀ t ∈ L, hc.atTime t = hg.atTime t) ∧ travel F L = travel G L := by
  obtain ⟨n',B',k',r⟩ := quiet_basis ha hl hn T
  obtain ⟨G,V,hg,hv,hd,he,_,hm⟩ := simultaneous B' k' hc hf hu
    (fun i => axes _ _ (r i)) (fun i => (r i).times) Finset.univ
  exact ⟨G,V,hg,added B' k',hv,hd,added_symmetric B' k',added_nonneg B' k',he,
    added_range B' k' (fun i => (r i).positive),hm,phase_travel hc hg hf hd hm⟩

assert_kernel_only phase_travel
assert_kernel_only simultaneous
assert_kernel_only added_apply
assert_kernel_only added_symmetric
assert_kernel_only added_nonneg
assert_kernel_only added_eigen
assert_kernel_only added_range
assert_kernel_only realize

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
