import TetraStereo.Combinatorics.ReplicationCuts

/-!
Replace the tests involving infinite lattice operations by tests on finite grids.
The proof needs neither continuity of rank on infinite joins nor a density bound.
-/
noncomputable section
namespace Graviterra.Replication
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {L : Type*} [CompleteLattice L] {R : Rank L}
    {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- Two-copy sum test on the finite mesh of step 1/m from -m to m.
Thresholds here are in unnormalized units. -/
def gridCut (X Y : ℝ → L) (m : ℕ) (a : ℝ) : L :=
  ⨆ i ∈ Finset.Icc (-((m:ℤ)^2)) ((m:ℤ)^2),
  ⨆ j ∈ Finset.Icc (-((m:ℤ)^2)) ((m:ℤ)^2),
  ⨆ _ : a ≤ (i:ℝ)/m + (j:ℝ)/m, X ((i:ℝ)/m) ⊓ Y ((j:ℝ)/m)

theorem gridCut_le (X Y : ℝ → L) (m : ℕ) (a : ℝ) :
    gridCut X Y m a ≤ sumCut X Y a := by
  refine iSup_le fun i => iSup_le fun _ => iSup_le fun j => iSup_le fun _ =>
    iSup_le fun h => le_iInf fun n => ?_
  refine le_iSup_of_le ((i:ℚ)/m) (le_iSup_of_le ((j:ℚ)/m) ?_)
  push_cast
  exact le_iSup_of_le ((sub_le_self a (width_pos n).le).trans h) le_rfl

private theorem roundDown {m : ℕ} (hm : 0 < (m:ℝ))
    {p : ℝ} (lo : -(m:ℝ) ≤ p) (hi : p ≤ (m:ℝ)) :
    ∃ i ∈ Finset.Icc (-((m:ℤ)^2)) ((m:ℤ)^2),
      (i:ℝ)/m ≤ p ∧ p < (i:ℝ)/m + 1/m := by
  refine ⟨⌊p*m⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Int.le_floor]
    push_cast
    nlinarith
  · rw [Int.floor_le_iff]
    push_cast
    nlinarith
  · exact (div_le_iff₀ hm).mpr (Int.floor_le _)
  · rw [← add_div, lt_div_iff₀ hm]
    exact Int.lt_floor_add_one _

/-- Lower the target strictly, then use any sufficiently fine and large grid.
A rectangle outside the mesh necessarily has a coordinate in a prescribed tail. -/
theorem sumCut_le_grid {X Y : ℝ → L} (hx : Antitone X) (hy : Antitone Y)
    {a b : ℝ} (hab : b < a) (K : ℝ) :
    ∀ᶠ m : ℕ in atTop, sumCut X Y a ≤ gridCut X Y m b ⊔ (X K ⊔ Y K) := by
  obtain ⟨n, hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (show 0 < (a-b)/2 by linarith))).exists
  change width n < (a-b)/2 at hn
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop K),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (K-a+width n)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4/(a-b)))]
    with m hm hK ht hw
  have small : 1/(m:ℝ) < (a-b)/4 := by
    rw [div_lt_iff₀ (by linarith : 0 < a-b)] at hw
    rw [div_lt_iff₀ hm]
    nlinarith
  refine iInf_le_of_le n (iSup_le fun p => iSup_le fun q => iSup_le fun h => ?_)
  by_cases hp : K ≤ (p:ℝ)
  · exact inf_le_left.trans ((hx hp).trans (le_sup_left.trans le_sup_right))
  by_cases hq : K ≤ (q:ℝ)
  · exact inf_le_right.trans ((hy hq).trans (le_sup_right.trans le_sup_right))
  obtain ⟨i, hi, hip, hi'⟩ := roundDown hm (p := (p:ℝ)) (by linarith) (by linarith)
  obtain ⟨j, hj, hjq, hj'⟩ := roundDown hm (p := (q:ℝ)) (by linarith) (by linarith)
  refine le_trans ?_ le_sup_left
  exact le_iSup_of_le i (le_iSup_of_le hi (le_iSup_of_le j (le_iSup_of_le hj
    (le_iSup_of_le (show b ≤ (i:ℝ)/m + (j:ℝ)/m by linarith) (inf_le_inf (hx hip) (hy hjq))))))

theorem Rank.withErrors {U V P Q D E : L}
    (h : U ≤ P ⊔ D) (k : V ≤ Q ⊔ E) :
    R.r (U ⊓ V) ≤ R.r (P ⊓ Q) + R.r D + R.r E := by
  have l := R.restrict (show P ≤ P ⊔ D from le_sup_left) (Q ⊔ E)
  have r := R.restrict (show Q ≤ Q ⊔ E from le_sup_left) P
  rw [inf_comm (Q ⊔ E) P, inf_comm Q P] at r
  linarith [R.mono (inf_le_inf h k), R.add P D, R.add Q E, R.nonneg (P ⊓ D), R.nonneg (Q ⊓ E)]

private theorem farTail {X : Plane → ℝ} (hx : Measurable X) :
    Tendsto (fun n : ℕ => μ.real {z | (n:ℝ) ≤ X z}) atTop (𝓝 0) := by
  let H (n : ℕ) := {z | (n:ℝ) ≤ X z}
  have anti : Antitone H := by
    intro i j h z hz
    exact le_trans (Nat.cast_le.mpr h : (i:ℝ) ≤ (j:ℝ)) hz
  have eq : (⋂ n, H n) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (X z)
    exact hn.not_ge (Set.mem_iInter.mp hz n)
  have lim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_le measurable_const hx).nullMeasurableSet) anti
    ⟨0, measure_ne_top μ _⟩
  rw [eq, measure_empty] at lim
  simpa only [ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp lim


/-- Only ranks of finite expressions at rational input thresholds appear here. -/
def FiniteTest (A B : Chart R μ) : Prop :=
  ∀ p q : ℚ, Tendsto (fun m => R.r
    (gridCut A.X B.X m (Real.sqrt 2 * p) ⊓ gridCut A.Y B.Y m (Real.sqrt 2 * q)))
    atTop (𝓝 (R.r (A.X p ⊓ A.Y q)))

variable {A B : Chart R μ}

theorem rationalOfFiniteTest (rep : FiniteTest A B) : RationalTest A B := by
  intro p q
  have target : μ.real (Ici (p:ℝ) ×ˢ Ici (q:ℝ)) = R.r (A.X p ⊓ A.Y q) :=
    (A.joint p q).symm
  rw [target]
  apply le_antisymm
  · let d (n : ℕ) : ℚ := 1/((n:ℚ)+1)
    have cast (n : ℕ) : (d n : ℝ) = width n := by unfold d width; push_cast; rfl
    have lim : Tendsto (fun n => R.r (A.X (p-d n:ℚ) ⊓ A.Y (q-d n:ℚ)))
        atTop (𝓝 (R.r (A.X p ⊓ A.Y q))) := by
      simp_rw [A.joint, Rat.cast_sub, cast]
      simpa only [one_mul] using closedTails μ measurable_fst measurable_snd p q zero_lt_one
    have lx : Tendsto (fun n : ℕ => R.r (A.X n)) atTop (𝓝 0) := by
      simp_rw [A.xmass]
      exact farTail measurable_fst
    have ly : Tendsto (fun n : ℕ => R.r (A.Y n)) atTop (𝓝 0) := by
      simp_rw [A.ymass]
      exact farTail measurable_snd
    have upper := (lim.add (lx.add lx)).add (ly.add ly)
    simp only [add_zero] at upper
    refine ge_of_tendsto upper (Eventually.of_forall fun n => ?_)
    have bound (s : ℚ) : Real.sqrt 2 * (↑(s-d n : ℚ):ℝ) < Real.sqrt 2 * s := by
      rw [Rat.cast_sub, cast]
      exact mul_lt_mul_of_pos_left (sub_lt_self _ (width_pos n)) (by positivity)
    refine ge_of_tendsto (((rep (p-d n) (q-d n)).add_const (R.r (A.X n) + R.r (A.X n))).add_const
      (R.r (A.Y n) + R.r (A.Y n))) ?_
    filter_upwards [sumCut_le_grid A.xanti B.xanti (bound p) n,
      sumCut_le_grid A.yanti B.yanti (bound q) n] with m h k
    have hb : R.r (B.X n) = R.r (A.X n) := (B.xmass n).trans (A.xmass n).symm
    have hc : R.r (B.Y n) = R.r (A.Y n) := (B.ymass n).trans (A.ymass n).symm
    have ex : R.r (A.X n ⊔ B.X n) ≤ R.r (A.X n) + R.r (A.X n) := by
      linarith [R.add (A.X n) (B.X n), R.nonneg (A.X n ⊓ B.X n)]
    have ey : R.r (A.Y n ⊔ B.Y n) ≤ R.r (A.Y n) + R.r (A.Y n) := by
      linarith [R.add (A.Y n) (B.Y n), R.nonneg (A.Y n ⊓ B.Y n)]
    exact (Rank.withErrors h k).trans (add_le_add (add_le_add le_rfl ex) ey)
  · exact le_of_tendsto (rep p q) (Eventually.of_forall fun m =>
      R.mono (inf_le_inf (gridCut_le _ _ _ _) (gridCut_le _ _ _ _)))

theorem gaussianOfFiniteTest (boxes : Boxes A B) (strict : StrictMono R.r)
    (rep : FiniteTest A B) (hx : MemLp Prod.fst 2 μ) (hy : MemLp Prod.snd 2 μ) :
    IsGaussian μ :=
  gaussianOfRationalTest boxes strict (rationalOfFiniteTest rep) hx hy

/-- The two-occurrence, two-copy special case of the selection inequalities.
Both sides use exclusively finite lattice expressions. -/
def MeshTest (A B : Chart R μ) : Prop :=
  ∀ p q : ℚ, ∀ m : ℕ, 0 < m →
    |R.r (gridCut A.X B.X m (Real.sqrt 2 * p) ⊓ gridCut A.Y B.Y m (Real.sqrt 2 * q)) -
      R.r (A.X p ⊓ A.Y q)| ≤ 2 * (2/(m:ℝ)^2 + 2/(m:ℝ))

omit [IsProbabilityMeasure μ] in
theorem finiteOfMeshTest (h : MeshTest A B) : FiniteTest A B := by
  have s := tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)
  have lim : Tendsto (fun m : ℕ => 2 * (2/(m:ℝ)^2 + 2/(m:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, div_mul_div_comm, mul_one, pow_two] using
      (((s.mul (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))).add s).const_mul 2)
  intro p q
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [eventually_gt_atTop 0, lim.eventually (gt_mem_nhds pos)] with m hm he
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (h p q m hm) he

theorem gaussianOfMeshTest (boxes : Boxes A B) (strict : StrictMono R.r)
    (h : MeshTest A B) (hx : MemLp Prod.fst 2 μ) (hy : MemLp Prod.snd 2 μ) :
    IsGaussian μ :=
  gaussianOfFiniteTest boxes strict (finiteOfMeshTest h) hx hy

/-- Exact rank of a pair of half-open cells. Each cell is read as the
difference of an upper rectangle and the join of its two neighbors.
The two differences are combined by mixed increments. -/
theorem fourDimensionalCell (boxes : Boxes A B)
    {p p' q q' s s' t t' : ℝ} (hp : p ≤ p') (hq : q ≤ q') (hs : s ≤ s') (ht : t ≤ t') :
    let P := A.slice p q
    let U := A.slice p' q ⊔ A.slice p q'
    let Q := B.slice s t
    let V := B.slice s' t ⊔ B.slice s t'
    (R.r (P ⊓ Q) - R.r (U ⊓ Q)) - (R.r (P ⊓ V) - R.r (U ⊓ V)) =
      (μ.prod μ).real ({z | (p ≤ z.1 ∧ z.1 < p') ∧ (q ≤ z.2 ∧ z.2 < q')} ×ˢ
                       {z | (s ≤ z.1 ∧ z.1 < s') ∧ (t ≤ z.2 ∧ z.2 < t')}) := by
  have l (C : Chart R μ) (a b : ℝ) : Local C.X C.Y (C.slice a b) := .inf (.fst a) (.snd b)
  dsimp only
  rw [measureReal_prod_prod, ← A.cellMass hp hq, ← B.cellMass hs ht,
    boxes (l A p q) (l B s t), boxes (.sup (l A p' q) (l A p q')) (l B s t),
    boxes (l A p q) (.sup (l B s' t) (l B s t')),
    boxes (.sup (l A p' q) (l A p q')) (.sup (l B s' t) (l B s t'))]
  ring

/-- Finite expressions built from rational cuts within one block. -/
inductive RationalLocal (C : Chart R μ) : L → Prop
  | fst (p : ℚ) : RationalLocal C (C.X p)
  | snd (q : ℚ) : RationalLocal C (C.Y q)
  | inf {U V : L} : RationalLocal C U → RationalLocal C V → RationalLocal C (U ⊓ V)
  | sup {U V : L} : RationalLocal C U → RationalLocal C V → RationalLocal C (U ⊔ V)

def RationalBoxes (A B : Chart R μ) : Prop :=
  ∀ {U V}, RationalLocal A U → RationalLocal B V → R.r (U ⊓ V) = R.r U * R.r V

private theorem approxMeet {U V : L} {u v : ℕ → L}
    (hu : ∀ n, U ≤ u n) (hv : ∀ n, V ≤ v n)
    (tu : Tendsto (fun n => R.r (u n)) atTop (𝓝 (R.r U)))
    (tv : Tendsto (fun n => R.r (v n)) atTop (𝓝 (R.r V))) :
    Tendsto (fun n => R.r (u n ⊓ v n)) atTop (𝓝 (R.r (U ⊓ V))) := by
  have upper := (tu.add tv).sub_const (R.r (U ⊔ V))
  rw [← R.add, add_sub_cancel_left] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun n => R.mono (inf_le_inf (hu n) (hv n))) fun n => ?_
  linarith [R.add (u n) (v n), R.mono (sup_le_sup (hu n) (hv n))]

theorem approximateLocal {U : L} (h : Local A.X A.Y U) :
    ∃ u : ℕ → L, (∀ n, RationalLocal A (u n)) ∧ (∀ n, U ≤ u n) ∧
      Tendsto (fun n => R.r (u n)) atTop (𝓝 (R.r U)) := by
  have single (t : ℝ) (X : ℝ → L) (anti : Antitone X)
      (rat : ∀ p : ℚ, RationalLocal A (X p))
      (lim : Tendsto (fun n => R.r (X (t-width n))) atTop (𝓝 (R.r (X t)))) :
      ∃ u : ℕ → L, (∀ n, RationalLocal A (u n)) ∧ (∀ n, X t ≤ u n) ∧
        Tendsto (fun n => R.r (u n)) atTop (𝓝 (R.r (X t))) := by
    choose p h₁ h₂ using fun n => exists_rat_btwn (sub_lt_self t (width_pos n))
    exact ⟨fun n => X (p n), fun n => rat _, fun n => anti (h₂ n).le,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
        (fun n => R.mono (anti (h₂ n).le)) (fun n => R.mono (anti (h₁ n).le))⟩
  induction h with
  | fst t =>
    refine single t A.X A.xanti RationalLocal.fst ?_
    simp_rw [A.xmass]
    simpa only [one_mul] using closedTail μ measurable_fst t zero_lt_one
  | snd t =>
    refine single t A.Y A.yanti RationalLocal.snd ?_
    simp_rw [A.ymass]
    simpa only [one_mul] using closedTail μ measurable_snd t zero_lt_one
  | inf _ _ ih ik =>
    obtain ⟨u, lu, hu, tu⟩ := ih
    obtain ⟨v, lv, hv, tv⟩ := ik
    exact ⟨fun n => u n ⊓ v n, fun n => .inf (lu n) (lv n), fun n => inf_le_inf (hu n) (hv n),
      approxMeet hu hv tu tv⟩
  | @sup P Q _ _ ih ik =>
    obtain ⟨u, lu, hu, tu⟩ := ih
    obtain ⟨v, lv, hv, tv⟩ := ik
    refine ⟨fun n => u n ⊔ v n, fun n => .sup (lu n) (lv n), fun n => sup_le_sup (hu n) (hv n), ?_⟩
    have lim := (tu.add tv).sub (approxMeet hu hv tu tv)
    have eq (U V : L) : R.r U + R.r V - R.r (U ⊓ V) = R.r (U ⊔ V) := by linarith [R.add U V]
    simp_rw [eq] at lim
    exact lim

theorem boxesOfRational (boxes : RationalBoxes A B) : Boxes A B := by
  intro U V p q
  obtain ⟨u, lu, hu, tu⟩ := approximateLocal (A := A) p
  obtain ⟨v, lv, hv, tv⟩ := approximateLocal (A := B) q
  have lim := approxMeet hu hv tu tv
  have eq (n : ℕ) := boxes (lu n) (lv n)
  simp_rw [eq] at lim
  exact tendsto_nhds_unique lim (tu.mul tv)

/-- Exact replication from a countable family of finite lattice tests.
No moment hypotheses are required at this step. -/
theorem tailReplicationOfRationalMesh (boxes : RationalBoxes A B) (strict : StrictMono R.r)
    (h : MeshTest A B) : TailReplication μ :=
  replicatedTails (boxesOfRational boxes) strict (rationalOfFiniteTest (finiteOfMeshTest h))

/-- Every replication and independence test is finite, in a given two-chart geometry. -/
theorem gaussianOfRationalMesh (boxes : RationalBoxes A B) (strict : StrictMono R.r)
    (h : MeshTest A B) (hx : MemLp Prod.fst 2 μ) (hy : MemLp Prod.snd 2 μ) :
    IsGaussian μ :=
  gaussianPair (tailReplicationOfRationalMesh boxes strict h) hx hy

end Graviterra.Replication
#print axioms Graviterra.Replication.gridCut_le
#print axioms Graviterra.Replication.sumCut_le_grid
#print axioms Graviterra.Replication.rationalOfFiniteTest
#print axioms Graviterra.Replication.gaussianOfFiniteTest
#print axioms Graviterra.Replication.gaussianOfMeshTest
#print axioms Graviterra.Replication.fourDimensionalCell
#print axioms Graviterra.Replication.boxesOfRational
#print axioms Graviterra.Replication.tailReplicationOfRationalMesh
#print axioms Graviterra.Replication.gaussianOfRationalMesh
