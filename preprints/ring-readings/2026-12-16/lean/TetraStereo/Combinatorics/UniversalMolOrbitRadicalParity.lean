import TetraStereo.Combinatorics.UniversalMolOrbitRadicalFlip

/-! # Exact extension of partially prescribed radical signs

An automorphism realizes the requested signs on the observed coordinates
exactly when those signs respect every product of nonzero observed
radicals lying in the base field. Zero coordinates have multiplier one.
For sufficiency, expand a product indicator and use translation to
cancel every nontrivial sign character. Only the measured products remain.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.OrbitRadical
noncomputable section

variable {ι : Type} (K : Subfield ℝ) (r : ι → ℝ)

theorem flip_prod (sq : ∀ i, r i ^ 2 ∈ K) (g : Aut K r) (S : Finset ι) :
    (g (∏ i ∈ S, gen K r i) : ℝ) = (∏ i ∈ S, flip K r g i) * ∏ i ∈ S, r i := by
  rw [map_prod]
  change (extension K r).val (∏ i ∈ S, g (gen K r i)) = _
  rw [map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => flip_apply K r sq g i

theorem parity_iff [Finite ι] (sq : ∀ i, r i ^ 2 ∈ K) (S : Finset ι)
    (nz : ∀ i ∈ S, r i ≠ 0) :
    (∏ i ∈ S, r i) ∈ K ↔ ∀ g : Aut K r, ∏ i ∈ S, flip K r g i = 1 := by
  have val : ((∏ i ∈ S, gen K r i : extension K r) : ℝ) = ∏ i ∈ S, r i :=
    map_prod (extension K r).val (gen K r) S
  rw [← val,fixed_iff K r sq]
  apply forall_congr'
  intro g
  rw [← Subtype.val_inj]
  rw [flip_prod K r sq,val]
  exact ⟨fun h => mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr nz)
    (h.trans (one_mul _).symm),fun h => by rw [h,one_mul]⟩

private theorem vanishes [Fintype (Aut K r)] (sq : ∀ i, r i ^ 2 ∈ K) (S : Finset ι)
    (h : ¬ ∀ g : Aut K r, ∏ i ∈ S, flip K r g i = 1) :
    ∑ g : Aut K r, ∏ i ∈ S, flip K r g i = 0 := by
  obtain ⟨a,ha⟩ := not_forall.mp h
  let F (g : Aut K r) := ∏ i ∈ S, flip K r g i
  have eq : F a * ∑ g, F g = ∑ g, F g := by
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective (a * ·) (Group.mulLeft_bijective a) _ _ fun g => ?_
    simp only [F,flip_mul K r sq,Finset.prod_mul_distrib]
  have z : (F a - 1) * ∑ g, F g = 0 := by rw [sub_mul,eq,one_mul,sub_self]
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ha)

private theorem weighted [Fintype (Aut K r)] (sq : ∀ i, r i ^ 2 ∈ K)
    (S : Finset ι) (s : ι → ℝ)
    (keep : ∀ T ⊆ S, (∀ g : Aut K r, ∏ i ∈ T, flip K r g i = 1) →
      ∏ i ∈ T, s i = 1) :
    (∑ g : Aut K r, ∏ i ∈ S, (1 + s i * flip K r g i)) =
      ∑ g : Aut K r, ∏ i ∈ S, (1 + flip K r g i) := by
  simp only [Finset.prod_one_add,Finset.prod_mul_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := S.powerset)]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [← Finset.mul_sum]
  by_cases p : ∀ g : Aut K r, ∏ i ∈ T, flip K r g i = 1
  · rw [keep T (Finset.mem_powerset.mp hT) p,one_mul]
  rw [vanishes K r sq T p,mul_zero]

private theorem realize [Finite ι] (sq : ∀ i, r i ^ 2 ∈ K)
    (S : Finset ι) (s : ι → ℝ) (unit : ∀ i ∈ S, s i = 1 ∨ s i = -1)
    (keep : ∀ T ⊆ S, (∀ g : Aut K r, ∏ i ∈ T, flip K r g i = 1) →
      ∏ i ∈ T, s i = 1) :
    ∃ g : Aut K r, ∀ i ∈ S, flip K r g i = s i := by
  classical
  letI := finite K r sq
  letI := Fintype.ofFinite (Aut K r)
  have pos : 0 < ∑ g : Aut K r, ∏ i ∈ S, (1 + flip K r g i) := by
    apply Finset.sum_pos'
    · exact fun g _ => Finset.prod_nonneg fun i _ => by
        rcases flip_eq K r sq g i with e|e <;> rw [e] <;> norm_num
    exact ⟨1,Finset.mem_univ _,Finset.prod_pos fun i _ => by
      rw [flip_one K r sq]; norm_num⟩
  rw [← weighted K r sq S s keep] at pos
  by_contra! bad
  apply pos.ne'
  apply Finset.sum_eq_zero
  intro g _
  obtain ⟨i,hi,wrong⟩ := bad g
  apply Finset.prod_eq_zero hi
  rcases unit i hi with hs|hs <;> rcases flip_eq K r sq g i with hf|hf
  · exact (wrong (hf.trans hs.symm)).elim
  · norm_num [hs,hf]
  · norm_num [hs,hf]
  exact (wrong (hf.trans hs.symm)).elim

/-- A local sign pattern has a simultaneous global realization exactly
when it respects every base-field product supported on its own labels. -/
theorem extend_iff [Finite ι] (sq : ∀ i, r i ^ 2 ∈ K) (S : Finset ι) (s : ι → ℝ) :
    (∃ g : Aut K r, ∀ i ∈ S, flip K r g i = s i) ↔
      (∀ i ∈ S, s i = 1 ∨ s i = -1) ∧ (∀ i ∈ S, r i = 0 → s i = 1) ∧
      ∀ T ⊆ S, (∀ i ∈ T, r i ≠ 0) → (∏ i ∈ T, r i) ∈ K → ∏ i ∈ T, s i = 1 := by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨fun i hi => hg i hi ▸ flip_eq K r sq g i,?_,?_⟩
    · intro i hi h
      exact (hg i hi).symm.trans (flip_zero K r sq g i h)
    intro T sub nz known
    rw [← Finset.prod_congr rfl (fun i hi => hg i (sub hi))]
    exact (parity_iff K r sq T nz).mp known g
  rintro ⟨unit,zero,keep⟩
  let P := S.filter (fun i => r i ≠ 0)
  have sub : P ⊆ S := Finset.filter_subset _ _
  have good (T : Finset ι) (ht : T ⊆ P) :
      (∀ g : Aut K r, ∏ i ∈ T, flip K r g i = 1) → ∏ i ∈ T, s i = 1 := by
    have nz : ∀ i ∈ T, r i ≠ 0 := fun i hi => (Finset.mem_filter.mp (ht hi)).2
    exact fun h => keep T (ht.trans sub) nz ((parity_iff K r sq T nz).mpr h)
  obtain ⟨g,hg⟩ := realize K r sq P s (fun i hi => unit i (sub hi)) good
  refine ⟨g,fun i hi => ?_⟩
  by_cases h : r i = 0
  · rw [flip_zero K r sq g i h,zero i hi h]
  exact hg i (Finset.mem_filter.mpr ⟨hi,h⟩)

theorem valid_iff [Finite ι] (sq : ∀ i, r i ^ 2 ∈ K) (s : ι → ℝ) :
    (∃ g : Aut K r, flip K r g = s) ↔
      (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ i, r i = 0 → s i = 1) ∧
      ∀ T : Finset ι, (∀ i ∈ T, r i ≠ 0) → (∏ i ∈ T, r i) ∈ K → ∏ i ∈ T, s i = 1 := by
  letI := Fintype.ofFinite ι
  simpa only [funext_iff,Finset.mem_univ,Finset.subset_univ,true_implies] using
    extend_iff K r sq Finset.univ s

assert_kernel_only valid_iff
assert_kernel_only flip_prod
assert_kernel_only parity_iff
assert_kernel_only extend_iff
end
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.OrbitRadical
