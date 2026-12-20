import TetraStereo.Combinatorics.RankDirected
import TetraStereo.Combinatorics.ReplicationFinite

/-!
# Obtain the Gaussian bridge from rational thresholds in a sequential rank geometry

Only rational cuts and finite joins and meets enter the input. Construct the
real cuts by intersecting from below in the distinguished lattice, including
any probability mass at the threshold. All thresholds in the finite mesh
tests are rational before normalization.
-/
noncomputable section
namespace Graviterra.RankDirected
open Filter Set MeasureTheory ProbabilityTheory Replication
open scoped Topology

section
variable {L : Type*} [CompleteLattice L] {R : Rank L}

/-- The operation of meeting with one fixed element preserves directed joins. -/
theorem meetDirected (strict : StrictMono R.r) (up : Ascending R.r)
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] {f : ι → L}
    (hf : Monotone f) (y : L) : (⨆ i, f i) ⊓ y = ⨆ i, f i ⊓ y := by
  have le : (⨆ i, f i ⊓ y) ≤ (⨆ i, f i) ⊓ y :=
    iSup_le fun i => inf_le_inf_right y (le_iSup f i)
  have bound : R.r ((⨆ i, f i) ⊓ y) - R.r (⨆ i, f i ⊓ y) ≤ 0 := by
    have lim := (tendsto_iSup strict up hf).const_sub (R.r (⨆ i, f i))
    rw [sub_self] at lim
    refine ge_of_tendsto lim (Eventually.of_forall fun i => ?_)
    exact le_trans (sub_le_sub_left (R.mono (le_iSup (fun j => f j ⊓ y) i)) _)
      (R.restrict (le_iSup f i) y)
  exact (le.eq_of_not_lt (fun h => (strict h).not_ge (sub_nonpos.mp bound))).symm

/-- Dually, joining a fixed element preserves filtered meets. -/
theorem joinFiltered (strict : StrictMono R.r) (down : Descending R.r)
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] {f : ι → L}
    (hf : Antitone f) (y : L) : (⨅ i, f i) ⊔ y = ⨅ i, f i ⊔ y := by
  have le : (⨅ i, f i) ⊔ y ≤ ⨅ i, f i ⊔ y :=
    le_iInf fun i => sup_le_sup_right (iInf_le f i) y
  have bound : R.r (⨅ i, f i ⊔ y) - R.r ((⨅ i, f i) ⊔ y) ≤ 0 := by
    have lim := (tendsto_iInf strict down hf).sub_const (R.r (⨅ i, f i))
    rw [sub_self] at lim
    refine ge_of_tendsto lim (Eventually.of_forall fun i => ?_)
    have a := R.add (f i) y
    have b := R.add (⨅ i, f i) y
    have c := R.mono (inf_le_inf_right y (iInf_le f i))
    have d := R.mono (iInf_le (fun j => f j ⊔ y) i)
    linarith
  exact le.eq_of_not_lt fun h => (strict h).not_ge (sub_nonpos.mp bound)

def extend (X : ℚ → L) (a : ℝ) := ⨅ p : ℚ, ⨅ _ : (p:ℝ) < a, X p

theorem extend_anti (X : ℚ → L) : Antitone (extend X) :=
  fun _ _ h => le_iInf fun p => le_iInf fun hp =>
    iInf_le_of_le p (iInf_le_of_le (lt_of_lt_of_le hp h) le_rfl)

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem extend_mass (strict : StrictMono R.r) (down : Descending R.r)
    {X Y : ℚ → L} (hx : Antitone X) (hy : Antitone Y)
    {Z W : Plane → ℝ} (hz : Measurable Z) (hw : Measurable W)
    (mass : ∀ p q : ℚ, R.r (X p ⊓ Y q) = μ.real {z | (p:ℝ) ≤ Z z ∧ (q:ℝ) ≤ W z})
    (a b : ℝ) : R.r (extend X a ⊓ extend Y b) = μ.real {z | a ≤ Z z ∧ b ≤ W z} := by
  let S := {u | ∃ p q : ℚ, (p:ℝ) < a ∧ (q:ℝ) < b ∧ u = X p ⊓ Y q}
  obtain ⟨p, hp⟩ := exists_rat_lt a
  obtain ⟨q, hq⟩ := exists_rat_lt b
  have nonempty : S.Nonempty := ⟨_, p, q, hp, hq, rfl⟩
  have dir : DirectedOn (· ≥ ·) S := by
    rintro _ ⟨i, j, hi, hj, rfl⟩ _ ⟨k, l, hk, hl, rfl⟩
    exact ⟨_, ⟨max i k, max j l, by simpa using max_lt hi hk, by simpa using max_lt hj hl, rfl⟩,
      inf_le_inf (hx (le_max_left _ _)) (hy (le_max_left _ _)),
      inf_le_inf (hx (le_max_right _ _)) (hy (le_max_right _ _))⟩
  have glb : IsGLB S (extend X a ⊓ extend Y b) := by
    constructor
    · rintro _ ⟨i, j, hi, hj, rfl⟩
      exact inf_le_inf (iInf_le_of_le i (iInf_le_of_le hi le_rfl))
        (iInf_le_of_le j (iInf_le_of_le hj le_rfl))
    · intro u hu
      exact le_inf (le_iInf fun i => le_iInf fun hi =>
        (hu ⟨i,q,hi,hq,rfl⟩).trans inf_le_left)
        (le_iInf fun j => le_iInf fun hj => (hu ⟨p,j,hp,hj,rfl⟩).trans inf_le_right)
  have rank := rank_sInf strict down nonempty dir
  rw [← glb.unique (isGLB_sInf S)] at rank
  apply le_antisymm
  · have lim := closedTails μ hz hw a b zero_lt_one
    refine ge_of_tendsto lim (Eventually.of_forall fun n => ?_)
    obtain ⟨i, lo, hi⟩ := exists_rat_btwn (sub_lt_self a (width_pos n))
    obtain ⟨j, lo', hj⟩ := exists_rat_btwn (sub_lt_self b (width_pos n))
    have e := rank.1 (mem_image_of_mem R.r (show X i ⊓ Y j ∈ S from ⟨i,j,hi,hj,rfl⟩))
    rw [mass] at e
    simp only [one_mul]
    exact e.trans (measureReal_mono fun z h => ⟨lo.le.trans h.1, lo'.le.trans h.2⟩)
  · apply rank.2
    rintro _ ⟨_, ⟨i, j, hi, hj, rfl⟩, rfl⟩
    rw [mass]
    exact measureReal_mono fun z h => ⟨hi.le.trans h.1, hj.le.trans h.2⟩

theorem extend_single (strict : StrictMono R.r) (down : Descending R.r)
    {X : ℚ → L} (hx : Antitone X) {Z : Plane → ℝ} (hz : Measurable Z)
    (mass : ∀ p : ℚ, R.r (X p) = μ.real {z | (p:ℝ) ≤ Z z})
    (a : ℝ) : R.r (extend X a) = μ.real {z | a ≤ Z z} := by
  have both (p q : ℚ) :
      R.r (X p ⊓ X q) = μ.real {z | (p:ℝ) ≤ Z z ∧ (q:ℝ) ≤ Z z} := by
    have eq : X p ⊓ X q = X (max p q) := by
      rcases le_total p q with h | h
      · rw [max_eq_right h, inf_eq_right.mpr (hx h)]
      · rw [max_eq_left h, inf_eq_left.mpr (hx h)]
    rw [eq, mass]
    simp only [Rat.cast_max, max_le_iff]
  simpa only [inf_idem, and_self] using extend_mass strict down hx hx hz hz both a a

theorem extend_rat (strict : StrictMono R.r) (down : Descending R.r)
    {X : ℚ → L} (hx : Antitone X) {Z : Plane → ℝ} (hz : Measurable Z)
    (mass : ∀ p : ℚ, R.r (X p) = μ.real {z | (p:ℝ) ≤ Z z}) (p : ℚ) :
    extend X p = X p := by
  have le : X p ≤ extend X p :=
    le_iInf fun q => le_iInf fun h => hx (Rat.cast_le.mp h.le)
  have eq : R.r (X p) = R.r (extend X p) :=
    (mass p).trans (extend_single strict down hx hz mass p).symm
  exact (le.eq_of_not_lt fun h => (strict h).ne eq).symm

end

section
variable {L : Type*} [Lattice L] {R : Rank L} {μ : Measure Plane}

/-- Two rational flags with a given joint probability law on rational rectangles. -/
structure RationalChart (R : Rank L) (μ : Measure Plane) where
  X : ℚ → L
  Y : ℚ → L
  xanti : Antitone X
  yanti : Antitone Y
  xmass : ∀ p : ℚ, R.r (X p) = μ.real {z | (p:ℝ) ≤ z.1}
  ymass : ∀ q : ℚ, R.r (Y q) = μ.real {z | (q:ℝ) ≤ z.2}
  joint : ∀ p q : ℚ, R.r (X p ⊓ Y q) = μ.real {z | (p:ℝ) ≤ z.1 ∧ (q:ℝ) ≤ z.2}

inductive Term (A : RationalChart R μ) : L → Prop
  | fst (p : ℚ) : Term A (A.X p)
  | snd (q : ℚ) : Term A (A.Y q)
  | inf {U V : L} : Term A U → Term A V → Term A (U ⊓ V)
  | sup {U V : L} : Term A U → Term A V → Term A (U ⊔ V)

def Products (A B : RationalChart R μ) : Prop :=
  ∀ {U V}, Term A U → Term B V → R.r (U ⊓ V) = R.r U * R.r V

variable [BoundedOrder L]

/-- Rational cuts, finite joins and finite meets only. -/
def mesh (X Y : ℚ → L) (m : ℕ) (a : ℝ) : L :=
  let S := Finset.Icc (-((m:ℤ)^2)) ((m:ℤ)^2)
  S.sup fun i => S.sup fun j =>
    if a ≤ (i:ℝ)/m + (j:ℝ)/m then X ((i:ℚ)/m) ⊓ Y ((j:ℚ)/m) else ⊥

def Tests (A B : RationalChart R μ) : Prop :=
  ∀ p q : ℚ, ∀ m : ℕ, 0 < m →
    |R.r (mesh A.X B.X m (Real.sqrt 2 * p) ⊓ mesh A.Y B.Y m (Real.sqrt 2 * q)) -
      R.r (A.X p ⊓ A.Y q)| ≤ 2 * (2/(m:ℝ)^2 + 2/(m:ℝ))

end

section
variable {L : Type*} [CompleteLattice L] {R : Rank L}
    {μ : Measure Plane} [IsProbabilityMeasure μ]

def liftChart (strict : StrictMono R.r) (down : Descending R.r) (A : RationalChart R μ) :
    Chart R μ where
  X := extend A.X
  Y := extend A.Y
  xanti := extend_anti _
  yanti := extend_anti _
  xmass := extend_single strict down A.xanti measurable_fst A.xmass
  ymass := extend_single strict down A.yanti measurable_snd A.ymass
  joint := extend_mass strict down A.xanti A.yanti measurable_fst measurable_snd A.joint

theorem restrict_term (strict : StrictMono R.r) (down : Descending R.r)
    {A : RationalChart R μ} {U : L} (h : RationalLocal (liftChart strict down A) U) :
    Term A U := by
  induction h with
  | fst p =>
    change Term A (extend A.X p)
    rw [extend_rat strict down A.xanti measurable_fst A.xmass]
    exact .fst _
  | snd p =>
    change Term A (extend A.Y p)
    rw [extend_rat strict down A.yanti measurable_snd A.ymass]
    exact .snd _
  | inf _ _ ih ik => exact .inf ih ik
  | sup _ _ ih ik => exact .sup ih ik

theorem grid_of_mesh {X Y : ℚ → L}
    (hx : ∀ p : ℚ, extend X p = X p) (hy : ∀ p : ℚ, extend Y p = Y p)
    (m : ℕ) (a : ℝ) : gridCut (extend X) (extend Y) m a = mesh X Y m a := by
  unfold mesh gridCut
  simp only [Finset.sup_eq_iSup]
  refine iSup_congr fun i => iSup_congr fun _ => iSup_congr fun j => iSup_congr fun _ => ?_
  by_cases h : a ≤ (i:ℝ)/m + (j:ℝ)/m
  · have ix := hx ((i:ℚ)/m)
    have jy := hy ((j:ℚ)/m)
    push_cast at ix jy
    simp [h, ix, jy]
  · simp [h]

theorem liftTests (strict : StrictMono R.r) (down : Descending R.r)
    {A B : RationalChart R μ} (h : Tests A B) :
    MeshTest (liftChart strict down A) (liftChart strict down B) := by
  have x (C : RationalChart R μ) := extend_rat strict down C.xanti measurable_fst C.xmass
  have y (C : RationalChart R μ) := extend_rat strict down C.yanti measurable_snd C.ymass
  intro p q m hm
  simp only [liftChart, grid_of_mesh (x A) (x B), grid_of_mesh (y A) (y B), x A, y A]
  exact h p q m hm

end

section
variable {L : Type*} [Lattice L] [BoundedOrder L] {R : Rank L}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {A B : RationalChart R μ}

/-- The input lattice has only binary operations, bounds, and sequence limits.
All the chart data and product identities concern rational cuts. -/
theorem replicate (strict : StrictMono R.r) (up : Ascending R.r) (down : Descending R.r)
    (boxes : Products A B) (tests : Tests A B) : TailReplication μ := by
  letI : CompleteLattice L := complete strict up down
  refine tailReplicationOfRationalMesh ?_ strict (liftTests strict down tests)
  intro U V hu hv
  exact boxes (restrict_term strict down hu) (restrict_term strict down hv)

/-- No real-threshold chart, arbitrary join or Gaussian law is supplied as input. -/
theorem gaussian (strict : StrictMono R.r) (up : Ascending R.r) (down : Descending R.r)
    (boxes : Products A B) (tests : Tests A B)
    (hx : MemLp Prod.fst 2 μ) (hy : MemLp Prod.snd 2 μ) : IsGaussian μ :=
  gaussianPair (replicate strict up down boxes tests) hx hy

end
end Graviterra.RankDirected

#print axioms Graviterra.RankDirected.meetDirected
#print axioms Graviterra.RankDirected.joinFiltered
#print axioms Graviterra.RankDirected.extend_mass
#print axioms Graviterra.RankDirected.extend_rat
#print axioms Graviterra.RankDirected.liftChart
#print axioms Graviterra.RankDirected.grid_of_mesh
#print axioms Graviterra.RankDirected.replicate
#print axioms Graviterra.RankDirected.gaussian
