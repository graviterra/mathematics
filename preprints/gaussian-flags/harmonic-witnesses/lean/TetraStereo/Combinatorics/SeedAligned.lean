import TetraStereo.Combinatorics.SeedSlots

/-! Simultaneous replication on the actual support of a finite term.
The same motion must be used for every occurrence. Unused labels have
no obligations. No arbitrary term rank equalities are input. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection Harmonic CopyGrid MeasureTheory Filter
open scoped Topology
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Table U W} {μ : Bool → Measure ℝ} [∀ s, IsProbabilityMeasure (μ s)]
  {P : Placement} {l : Label} {m n : ℕ} {x : ℕ → Label → U 1} {g : ℕ → Motion T}

def owns (P : Placement) (l : Label) := Supported (P.source (P.block l)) l

/-- The raw geometric comparison of a moved primitive and a normalized
total. The geometric alignment is independent of the grid parameter. -/
structure Aligned (T : Table U W) (μ : Measure ℝ) (x : Label → U 1)
    (g : Motion T) (P : Placement) (l : Label) (i : ℕ) where
  source : Flag U
  total : Flag U
  starts : source l.threshold = g.f (x l)
  sum : Total T x (List.ofFn (P.axis l)) total
  pair : Paired T μ i (P.copies (P.block l)) source
    (fun p => total (Real.sqrt (P.copies (P.block l)) * p))

abbrev stages (T : Table U W) (hz : ∀ k, T.r (T.zero k) = 0) (x : ℕ → Label → U 1)
    (i : ℕ) := read T hz (x i)

theorem moved {hz : ∀ k, T.r (T.zero k) = 0} (h : Rows (stages T hz x) μ)
    (hl : owns P l) (hm : 0 < m)
    (A : ∀ i, Aligned T (μ l.sign) (x i) (g i) P l i) :
    upTo (fun i => (m:ℝ)^2 * T.d ((g i).f (x i l)) (T.run (x i) (cells P.plan m l)))
      ((P.plan.rows l).length * (1+(m:ℝ))) := by
  let q := P.copies (P.block l)
  let p := l.threshold
  let Y := fun i => (A i).total (Real.sqrt q * p)
  let Z := fun i => T.run (x i) (cells P.plan m l)
  have hq : 0 < q := P.positive _
  have ranks (i : ℕ) := pairedRanks hq (A i).pair p
  have lim : Tendsto (fun i => T.d ((g i).f (x i l)) (Y i)) atTop (𝓝 0) := by
    apply (copyDistance (h.moments l.sign) p hq).congr'
    refine Eventually.of_forall fun i => ?_
    obtain ⟨a,b,c⟩ := ranks i
    rw [upperTail] at b
    have same : T.r (T.meet (Y i) ((A i).source p)) =
        T.r (T.meet ((A i).source p) (Y i)) :=
      T.congr (by rw [T.rawMeet,T.rawMeet,inf_comm])
    dsimp only
    rw [← (A i).starts]
    change _ = T.d ((A i).source p) (Y i)
    change T.r (Y i) = _ at b
    change T.r (T.meet _ (Y i)) = _ at c
    unfold Table.d Table.loss
    rw [same,a,b,c]
    ring
  have sub (i : ℕ) : T.raw (Z i) ≤ T.raw (Y i) := by
    have b := (A i).sum.fits m p
    rw [List.length_ofFn] at b
    exact b
  have mesh := error (h.moments l.sign) hq hm p (h.copies P hl)
  have len : (P.plan.rows l).length = q := List.length_ofFn
  rw [len]
  intro ε he
  filter_upwards [mesh _ (half_pos he),
    Metric.tendsto_nhds.mp (lim.const_mul ((m:ℝ)^2)) _ (half_pos he)] with i e u
  rw [Real.dist_eq,mul_zero,sub_zero,abs_lt] at u
  have bound := mul_le_mul_of_nonneg_left
    (T.dTri ((g i).f (x i l)) (Y i) (Z i)) (sq_nonneg (m:ℝ))
  have mass : T.r (Y i) = (ensemble (μ l.sign) i q).real (upper q p) := (ranks i).2.1
  rw [distanceInside (sub i),mass,mul_add] at bound
  change (m:ℝ)^2 * ((ensemble (μ l.sign) i q).real (upper q p) - T.r (Z i)) ≤ _ at e
  exact bound.trans (by linarith only [e,u.2])

#print axioms moved
end
end Graviterra.Seed
