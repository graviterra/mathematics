import TetraStereo.Combinatorics.ReplicationLaw

/-!
A mixed rank increment in the first block pays for every subspace from
the second block that fits over that cell. Only ranks of finite meets,
joins and disjoint products are used. The lattice need not be distributive.
-/
noncomputable section
namespace Graviterra.Replication
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {L : Type*} [Lattice L]

/-- Valuation on a mass-one rank geometry. -/
structure Rank (L : Type*) [Lattice L] where
  r : L → ℝ
  nonneg : ∀ A, 0 ≤ r A
  le_one : ∀ A, r A ≤ 1
  mono : Monotone r
  add : ∀ A B, r (A ⊔ B) + r (A ⊓ B) = r A + r B

namespace Rank
variable (R : Rank L)

/-- Restriction can only decrease a nested rank increment. -/
theorem restrict {A B : L} (h : B ≤ A) (W : L) :
    R.r (A ⊓ W) - R.r (B ⊓ W) ≤ R.r A - R.r B := by
  have l : B ⊔ (A ⊓ W) ≤ A := sup_le h inf_le_left
  have e := R.add B (A ⊓ W)
  rw [← inf_assoc, inf_eq_left.mpr h] at e
  linarith [R.mono l]

/-- Box lower bound. Take P = X ∩ Y, A and B its two smaller
neighboring rectangles. V is a test on the independent block. -/
theorem cell {P A B W V : L} (ha : A ≤ P) (hb : B ≤ P)
    (fits : P ⊓ V ≤ W)
    (prod : R.r (P ⊓ V) = R.r P * R.r V)
    (prod' : R.r ((A ⊔ B) ⊓ V) = R.r (A ⊔ B) * R.r V) :
    (R.r P - R.r (A ⊔ B)) * R.r V ≤
      (R.r (P ⊓ W) - R.r (A ⊓ W)) -
      (R.r (B ⊓ W) - R.r ((A ⊓ B) ⊓ W)) := by
  have bound : ((A ⊔ B) ⊓ W) ⊔ (P ⊓ V) ≤ P ⊓ W :=
    sup_le (inf_le_inf_right _ (sup_le ha hb)) (le_inf inf_le_left fits)
  have h : ((A ⊔ B) ⊓ W) ⊓ (P ⊓ V) = (A ⊔ B) ⊓ V := by
    rw [inf_assoc, inf_eq_right.mpr fits, ← inf_assoc, inf_eq_left.mpr (sup_le ha hb)]
  have e := R.add ((A ⊔ B) ⊓ W) (P ⊓ V)
  rw [h] at e
  have bound' : (A ⊓ W) ⊔ (B ⊓ W) ≤ (A ⊔ B) ⊓ W :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have e' := R.add (A ⊓ W) (B ⊓ W)
  rw [show (A ⊓ W) ⊓ (B ⊓ W) = (A ⊓ B) ⊓ W by ac_rfl] at e'
  rw [sub_mul, ← prod, ← prod']
  linarith [R.mono bound, R.mono bound']

end Rank

section Cover
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
def band (X : Ω → ℝ) (p q : ℝ) (E : Set Ω) := {z | z ∈ E ∧ p ≤ X z ∧ X z < q}

/-- A finite sum on a regular mesh. No measurability or boundary assumptions
on the event are required for this one-sided estimate. -/
theorem stripBudget (E : Set Ω) (X : Ω → ℝ) (F : ℝ → ℝ)
    {δ : ℝ} (step : ∀ p, μ.real (band X p (p+δ) E) ≤ F p - F (p+δ))
    (p : ℝ) (n : ℕ) :
    μ.real (band X p (p+n*δ) E) ≤ F p - F (p+n*δ) := by
  induction n with
  | zero =>
    have h : band X p p E = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
      h.2.2.not_ge h.2.1
    simp [h]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have inc : band X p (p+n*δ+δ) E ⊆
        band X p (p+n*δ) E ∪ band X (p+n*δ) (p+n*δ+δ) E := by
      intro z h
      rcases lt_or_ge (X z) (p+n*δ) with l | l
      · exact Or.inl ⟨h.1, h.2.1, l⟩
      · exact Or.inr ⟨h.1, l, h.2.2⟩
    exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih (step (p+n*δ))).trans (by linarith)))

theorem cover (E : Set Ω) (X : Ω → ℝ) (F : ℝ → ℝ) {B δ : ℝ} (hδ : 0 < δ)
    (nonneg : ∀ p, 0 ≤ F p) (budget : ∀ p, F p ≤ B)
    (step : ∀ p, μ.real (band X p (p+δ) E) ≤ F p - F (p+δ)) :
    μ.real E ≤ B := by
  let S (n : ℕ) := band X (-(n:ℝ)*δ) (n*δ) E
  have mono : Monotone S := by
    intro m n h z hz
    have l := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : (m:ℝ) ≤ n) hδ.le
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have eq : (⋃ n, S n) = E := by
    ext z
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨_, h⟩ => h.1, fun hz => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (|X z| / δ)
    have h := abs_lt.mp ((div_lt_iff₀ hδ).mp hn)
    exact ⟨n, hz, by linarith [h.1], h.2⟩
  have lim := tendsto_measure_iUnion_atTop (μ := μ) mono
  rw [eq] at lim
  refine le_of_tendsto (ENNReal.tendsto_toReal (measure_ne_top μ E) |>.comp lim)
    (Eventually.of_forall fun n => ?_)
  have h := stripBudget μ E X F step (-(n:ℝ)*δ) (n+n)
  rw [show -(n:ℝ)*δ + (↑(n+n:ℕ):ℝ)*δ = n*δ by push_cast; ring] at h
  exact h.trans (sub_le_self _ (nonneg _)) |>.trans (budget _)

end Cover

abbrev Plane := ℝ × ℝ
abbrev Copies := Plane × Plane

/-- Independently supported expressions used by the argument. -/
inductive Local (X Y : ℝ → L) : L → Prop
  | fst (a : ℝ) : Local X Y (X a)
  | snd (b : ℝ) : Local X Y (Y b)
  | inf {A B : L} : Local X Y A → Local X Y B → Local X Y (A ⊓ B)
  | sup {A B : L} : Local X Y A → Local X Y B → Local X Y (A ⊔ B)

/-- Two dependent readings, with their own joint measure. -/
structure Chart (R : Rank L) (μ : Measure Plane) where
  X : ℝ → L
  Y : ℝ → L
  xanti : Antitone X
  yanti : Antitone Y
  xmass : ∀ p, R.r (X p) = μ.real {z | p ≤ z.1}
  ymass : ∀ q, R.r (Y q) = μ.real {z | q ≤ z.2}
  joint : ∀ p q, R.r (X p ⊓ Y q) = μ.real {z | p ≤ z.1 ∧ q ≤ z.2}

variable {R : Rank L} {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- The unary part of (A2) on disjoint blocks. -/
def Boxes (A B : Chart R μ) : Prop :=
  ∀ {U V}, Local A.X A.Y U → Local B.X B.Y V → R.r (U ⊓ V) = R.r U * R.r V

omit [IsProbabilityMeasure μ] in
theorem Rank.distribute {A B : Chart R μ} (h : Boxes A B)
    {U V W : L} (hu : Local A.X A.Y U) (hv : Local B.X B.Y V)
    (hw : Local B.X B.Y W) (strict : StrictMono R.r) :
    U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W) := by
  have eq := R.add (U ⊓ V) (U ⊓ W)
  rw [show (U ⊓ V) ⊓ (U ⊓ W) = U ⊓ (V ⊓ W) by ac_rfl,
      h hu hv, h hu hw, h hu (.inf hv hw)] at eq
  have le : (U ⊓ V) ⊔ (U ⊓ W) ≤ U ⊓ (V ⊔ W) :=
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  by_contra ne
  have lt := strict (lt_of_le_of_ne le (Ne.symm ne))
  rw [h hu (.sup hv hw)] at lt
  linarith [congrArg (R.r U * ·) (R.add V W)]

namespace Chart
variable (A : Chart R μ)

def slice (p q : ℝ) : L := A.X p ⊓ A.Y q

theorem cellMass {p p' q q' : ℝ} (hp : p ≤ p') (hq : q ≤ q') :
    R.r (A.slice p q) - R.r (A.slice p' q ⊔ A.slice p q') =
      μ.real {z | (p ≤ z.1 ∧ z.1 < p') ∧ (q ≤ z.2 ∧ z.2 < q')} := by
  let D (u v : ℝ) : Set Plane := {z | u ≤ z.1 ∧ v ≤ z.2}
  have md (u v : ℝ) : MeasurableSet (D u v) := measurableSet_Ici.prod measurableSet_Ici
  have hu := measureReal_union_add_inter (μ := μ) (s := D p' q) (md p q')
  have hd := measureReal_inter_add_diff (μ := μ) (s := D p q) ((md p' q).union (md p q'))
  rw [show D p' q ∩ D p q' = D p' q' by
        ext z; simp only [D, mem_inter_iff, mem_setOf_eq]; grind] at hu
  rw [show D p q ∩ (D p' q ∪ D p q') = D p' q ∪ D p q' by
        ext z; simp only [D, mem_inter_iff, mem_union, mem_setOf_eq]; grind,
      show D p q \ (D p' q ∪ D p q') = {z | (p ≤ z.1 ∧ z.1 < p') ∧ (q ≤ z.2 ∧ z.2 < q')} by
        ext z; simp only [D, mem_setOf_eq]; grind] at hd
  have e := R.add (A.slice p' q) (A.slice p q')
  have eq : A.slice p' q ⊓ A.slice p q' = A.slice p' q' := by
    unfold slice
    rw [inf_inf_inf_comm, inf_eq_left.mpr (A.xanti hp), inf_eq_right.mpr (A.yanti hq)]
  rw [eq] at e
  simp only [slice, A.joint] at e ⊢
  unfold D at hu hd
  linarith

end Chart

/-- Every point of the event in one first-block cell has its second copy in
a test that fits under W above the entire upper rectangle. Telescope the
mixed rank increments in both directions and exhaust the plane. -/
theorem rectangleBudget {A B : Chart R μ} (h : Boxes A B) (W : L) (E : Set Copies)
    {δ : ℝ} (hδ : 0 < δ)
    (fit : ∀ p q, ∃ V H, Local B.X B.Y V ∧ R.r V = μ.real H ∧
      A.slice p q ⊓ V ≤ W ∧
      ∀ z ∈ E, z.1.1 < p+δ → z.1.2 < q+δ → z.2 ∈ H) :
    (μ.prod μ).real E ≤ R.r W := by
  refine cover _ E (fun z => z.1.1) (fun p => R.r (A.X p ⊓ W)) hδ
    (fun _ => R.nonneg _) (fun _ => R.mono inf_le_right) fun p => ?_
  have hp : p ≤ p+δ := by linarith
  refine cover _ _ (fun z => z.1.2)
    (fun q => R.r (A.slice p q ⊓ W) - R.r (A.slice (p+δ) q ⊓ W)) hδ
    (fun q => sub_nonneg.mpr (R.mono (inf_le_inf_right _
      (inf_le_inf_right _ (A.xanti hp))))) (fun q => ?_) fun q => ?_
  · simpa only [Chart.slice, inf_right_comm (A.X p) W, inf_right_comm (A.X (p+δ)) W]
      using R.restrict (inf_le_inf_right W (A.xanti hp)) (A.Y q)
  · obtain ⟨V,H,hV,hH,le,inc⟩ := fit p q
    have hq : q ≤ q+δ := by linarith
    have l (u v) : Local A.X A.Y (A.slice u v) := .inf (.fst u) (.snd v)
    have e := R.cell (inf_le_inf_right (A.Y q) (A.xanti hp))
      (inf_le_inf_left (A.X p) (A.yanti hq)) le (h (l p q) hV)
      (h (.sup (l (p+δ) q) (l p (q+δ))) hV)
    have eq : A.slice (p+δ) q ⊓ A.slice p (q+δ) = A.slice (p+δ) (q+δ) := by
      unfold Chart.slice
      rw [inf_inf_inf_comm, inf_eq_left.mpr (A.xanti hp), inf_eq_right.mpr (A.yanti hq)]
    change (R.r (A.slice p q) - R.r (A.slice (p+δ) q ⊔ A.slice p (q+δ))) * R.r V ≤
      (R.r (A.slice p q ⊓ W) - R.r (A.slice (p+δ) q ⊓ W)) -
      (R.r (A.slice p (q+δ) ⊓ W) - R.r ((A.slice (p+δ) q ⊓ A.slice p (q+δ)) ⊓ W)) at e
    rw [eq, A.cellMass hp hq, hH, ← measureReal_prod_prod] at e
    refine le_trans ?_ e
    refine measureReal_mono ?_
    intro z hz
    exact ⟨⟨hz.1.2, hz.2⟩, inc z hz.1.1 hz.1.2.2 hz.2.2⟩

end Graviterra.Replication
#print axioms Graviterra.Replication.Rank.cell
#print axioms Graviterra.Replication.rectangleBudget
