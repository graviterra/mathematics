import TetraStereo.Combinatorics.RectGaussian
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Transfer lower bounds on integrals by finitely many rational tests

An open subgraph is exhausted from inside by finite unions of boxes with
rational horizontal cuts. This avoids any countability assumption on the
filter and works even for singular joint laws and atomic marginals.
-/
namespace Graviterra.Replication
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
noncomputable section

variable {μ : Measure Plane} [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} {ν : ι → Measure Plane} [∀ i, IsProbabilityMeasure (ν i)]

private lemma rational_ico
    (c : ∀ p q : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1 ∧ q ≤ z.2}) l
      (𝓝 (μ.real {z | p ≤ z.1 ∧ q ≤ z.2})))
    (p q r s : ℚ) :
    Tendsto (fun i => (ν i).real (Ico (p : ℝ) q ×ˢ Ico (r : ℝ) s)) l
      (𝓝 (μ.real (Ico (p : ℝ) q ×ˢ Ico (r : ℝ) s))) := by
  let C (t : Set Plane) := Tendsto (fun i => (ν i).real t) l (𝓝 (μ.real t))
  have cut {a b : Set Plane} (mb : MeasurableSet b) (ca : C a) (ci : C (a ∩ b)) :
      C (a \ b) := by
    have eq (ρ : Measure Plane) [IsProbabilityMeasure ρ] :
        ρ.real (a \ b) = ρ.real a - ρ.real (a ∩ b) :=
      eq_sub_of_add_eq (measureReal_diff_add_inter mb)
    simp only [C, eq]
    exact ca.sub ci
  have aux (t : ℚ) : C (Ici (t : ℝ) ×ˢ Ico (r : ℝ) s) := by
    have h := cut (a := Ici (t : ℝ) ×ˢ Ici (r : ℝ)) (b := Ici (t : ℝ) ×ˢ Ici (s : ℝ))
      (measurableSet_Ici.prod measurableSet_Ici) (c t r) (by
        rw [prod_inter_prod, inter_self, Ici_inter_Ici]
        simpa only [Rat.cast_max] using c t (max r s))
    simpa only [prod_diff_prod, Ici_diff_Ici, diff_self, empty_prod, union_empty] using h
  have h := cut (b := Ici (q : ℝ) ×ˢ Ico (r : ℝ) s)
    (measurableSet_Ici.prod measurableSet_Ico) (aux p) (by
      rw [prod_inter_prod, inter_self, Ici_inter_Ici]
      simpa only [Rat.cast_max] using aux (max p q))
  simpa only [prod_diff_prod, Ici_diff_Ici, diff_self, prod_empty, empty_union, C] using h

private def Prism (b : Set (Plane × ℝ)) : Prop :=
  ∃ p q r s : ℚ, ∃ a d : ℝ, b = (Ico (p : ℝ) q ×ˢ Ico (r : ℝ) s) ×ˢ Ioo a d

private lemma Prism.inter {b b' : Set (Plane × ℝ)} (h : Prism b) (h' : Prism b') :
    Prism (b ∩ b') := by
  obtain ⟨p,q,r,s,a,d,rfl⟩ := h
  obtain ⟨p',q',r',s',a',d',rfl⟩ := h'
  refine ⟨max p p', min q q', max r r', min s s', max a a', min d d', ?_⟩
  simp only [prod_inter_prod, Ico_inter_Ico, Ioo_inter_Ioo, Rat.cast_max, Rat.cast_min]

private structure VolumeTest (μ : Measure Plane) (ν : ι → Measure Plane)
    (l : Filter ι) (b : Set (Plane × ℝ)) : Prop where
  ms : MeasurableSet b
  fin : ∀ ρ : Measure Plane, ∀ [IsProbabilityMeasure ρ], ρ.prod volume b ≠ ∞
  lim : Tendsto (fun i => ((ν i).prod volume).real b) l (𝓝 ((μ.prod volume).real b))

private lemma VolumeTest.union {a b : Set (Plane × ℝ)} (u : VolumeTest μ ν l a)
    (v : VolumeTest μ ν l b) (h : VolumeTest μ ν l (a ∩ b)) : VolumeTest μ ν l (a ∪ b) := by
  refine ⟨u.ms.union v.ms, fun ρ _ => ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨u.fin ρ, v.fin ρ⟩) (measure_union_le _ _), ?_⟩
  have eq (ρ : Measure Plane) [IsProbabilityMeasure ρ] :
      (ρ.prod volume).real (a ∪ b) = (ρ.prod volume).real a + (ρ.prod volume).real b -
        (ρ.prod volume).real (a ∩ b) :=
    eq_sub_of_add_eq (measureReal_union_add_inter v.ms (u.fin ρ) (v.fin ρ))
  simp only [eq]
  exact (u.lim.add v.lim).sub h.lim

private lemma volume_prisms
    (c : ∀ p q : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1 ∧ q ≤ z.2}) l
      (𝓝 (μ.real {z | p ≤ z.1 ∧ q ≤ z.2})))
    {α : Type*} (s : Finset α) (B : α → Set (Plane × ℝ)) (hb : ∀ i, Prism (B i)) :
    VolumeTest μ ν l (⋃ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact ⟨MeasurableSet.empty, fun _ _ => by simp, by simp; exact tendsto_const_nhds⟩
  | @insert j s _ ih =>
    rw [Finset.set_biUnion_insert]
    refine VolumeTest.union ?_ (ih B hb) ?_
    · obtain ⟨p,q,r,t,a,d,h⟩ := hb j
      rw [h]
      refine ⟨(measurableSet_Ico.prod measurableSet_Ico).prod measurableSet_Ioo, ?_, ?_⟩
      · intro ρ _
        rw [Measure.prod_prod, Real.volume_Ioo]
        exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
      · simp only [measureReal_prod_prod]
        exact (rational_ico c p q r t).mul_const _
    · simp only [inter_iUnion]
      exact ih (fun i => B j ∩ B i) (fun i => (hb j).inter (hb i))

private lemma prism_cover {W : Set (Plane × ℝ)} (h : IsOpen W) :
    W ⊆ ⋃ b : {s : Set (Plane × ℝ) // Prism s ∧ s ⊆ W}, interior b.val := by
  have cut {x : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 x) :
      ∃ p q : ℚ, Ico (p : ℝ) q ∈ 𝓝 x ∧ Ico (p : ℝ) q ⊆ u := by
    obtain ⟨a,b,⟨ax,xb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
    obtain ⟨p,ap,px⟩ := exists_rat_btwn ax
    obtain ⟨q,xq,qb⟩ := exists_rat_btwn xb
    exact ⟨p,q,Ico_mem_nhds_iff.mpr ⟨px,xq⟩,
      fun _ hz => sub ⟨ap.trans_le hz.1, hz.2.trans qb⟩⟩
  rintro ⟨⟨x,y⟩,z⟩ hw
  obtain ⟨u,hu,v,hv,sub⟩ := mem_nhds_prod_iff.mp (h.mem_nhds hw)
  obtain ⟨t,ht,w,hw,sub'⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨p,q,mp,sp⟩ := cut ht
  obtain ⟨r,s,mr,sr⟩ := cut hw
  obtain ⟨a,b,hz,sz⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  exact mem_iUnion.mpr ⟨⟨_, ⟨p,q,r,s,a,b,rfl⟩,
    (prod_mono ((prod_mono sp sr).trans sub') sz).trans sub⟩,
    mem_interior_iff_mem_nhds.mpr (prod_mem_nhds (prod_mem_nhds mp mr) (Ioo_mem_nhds hz.1 hz.2))⟩

private lemma open_volume_lower
    (c : ∀ p q : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1 ∧ q ≤ z.2}) l
      (𝓝 (μ.real {z | p ≤ z.1 ∧ q ≤ z.2})))
    {W : Set (Plane × ℝ)} (h : IsOpen W)
    (fin : μ.prod volume W ≠ ∞) (fin' : ∀ i, (ν i).prod volume W ≠ ∞)
    {t : ℝ} (ht : 0 ≤ t) (lt : t < (μ.prod volume).real W) :
    ∀ᶠ i in l, t < ((ν i).prod volume).real W := by
  obtain ⟨K,sub,hK,bound⟩ := h.measurableSet.exists_lt_isCompact_of_ne_top fin
    ((ENNReal.ofReal_lt_iff_lt_toReal ht fin).mpr lt)
  let A := {s : Set (Plane × ℝ) // Prism s ∧ s ⊆ W}
  obtain ⟨s, cover⟩ := hK.elim_finite_subcover (fun b : A => interior b.val)
    (fun _ => isOpen_interior) (sub.trans (prism_cover h))
  let U := ⋃ b ∈ s, b.val
  have low : K ⊆ U := cover.trans (iUnion₂_mono fun _ _ => interior_subset)
  have high : U ⊆ W := iUnion₂_subset fun b _ => b.property.2
  have lim : VolumeTest μ ν l U := volume_prisms c s (fun b => b.val) fun b => b.property.1
  have below : t < (μ.prod volume).real U :=
    (ENNReal.ofReal_lt_iff_lt_toReal ht (lim.fin μ)).mp (bound.trans_le (measure_mono low))
  filter_upwards [lim.lim.eventually (lt_mem_nhds below)] with i hi
  exact hi.trans_le (measureReal_mono high (fin' i))

/-- Any strict lower bound on a nonnegative continuous expectation transfers
to the stages, using only joint tests at rational thresholds. -/
theorem rational_integral_lower
    (c : ∀ p q : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1 ∧ q ≤ z.2}) l
      (𝓝 (μ.real {z | p ≤ z.1 ∧ q ≤ z.2})))
    {f : Plane → ℝ} (cont : Continuous f) (pos : ∀ z, 0 ≤ f z)
    (u : Integrable f μ) (v : ∀ i, Integrable f (ν i))
    {t : ℝ} (lt : t < ∫ z, f z ∂μ) :
    ∀ᶠ i in l, t < ∫ z, f z ∂ν i := by
  rcases lt_or_ge t 0 with neg | ht
  · exact Eventually.of_forall fun _ => neg.trans_le (integral_nonneg pos)
  let W := regionBetween (0 : Plane → ℝ) f univ
  have h : IsOpen W := by
    have eq : W = {p : Plane × ℝ | 0 < p.2} ∩ {p : Plane × ℝ | p.2 < f p.1} := by
      ext p; simp [W,regionBetween]
    rw [eq]
    exact (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (cont.comp continuous_fst))
  have vol (ρ : Measure Plane) [IsProbabilityMeasure ρ] (int : Integrable f ρ) :
      ρ.prod volume W = ENNReal.ofReal (∫ z, f z ∂ρ) := by
    simpa only [W, sub_zero, setIntegral_univ] using
      volume_regionBetween_eq_integral (f := (0 : Plane → ℝ)) (g := f) (μ := ρ)
        (integrable_zero _ _ _).integrableOn int.integrableOn MeasurableSet.univ
        (fun z _ => pos z)
  have fin (ρ : Measure Plane) [IsProbabilityMeasure ρ] (int : Integrable f ρ) :
      ρ.prod volume W ≠ ∞ := (vol ρ int).symm ▸ ENNReal.ofReal_ne_top
  have realVol (ρ : Measure Plane) [IsProbabilityMeasure ρ] (int : Integrable f ρ) :
      (ρ.prod volume).real W = ∫ z, f z ∂ρ := by
    rw [measureReal_def, vol ρ int, ENNReal.toReal_ofReal (integral_nonneg pos)]
  have res := open_volume_lower c h (fin μ u) (fun i => fin (ν i) (v i)) ht
    (lt.trans_eq (realVol μ u).symm)
  simpa only [fun i => realVol (ν i) (v i)] using res

#print axioms rational_integral_lower

end
end Graviterra.Replication
