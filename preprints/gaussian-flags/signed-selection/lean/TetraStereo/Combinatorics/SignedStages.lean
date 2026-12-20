import TetraStereo.Combinatorics.SignedPairs
import TetraStereo.Combinatorics.HarmonicTerms

/-! Supply signed selection from stage-wise estimates. The rank of a
general term need never converge. The two gate grids need only have a
common upper space at each stage, of asymptotic rank one half, and
separate one-sided rank estimates. -/
namespace Graviterra.SignedSelection
open RankForcing SignedOrbit RankClauses BoxTerms Filter MeasureTheory
  ProbabilityTheory Harmonic Set
open scoped Topology
noncomputable section
variable {n : ℕ} {R : ℕ → Rules}

def good (R : ℕ → Rules) (d : Clause Label) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, d.1.val (R i) ≤ d.2.val (R i) + ε

theorem ofStages (ind : ∀ i, Independent disjointBoxes (R i))
    (h : ∀ d ∈ requests, good R d) : feasible := by
  intro e c _ pure
  let x := fun i => encode e (R i)
  have eq (j : ℕ) (ε : ℝ) (pos : 0 < ε) :
      ∀ᶠ i in atTop, (c j).1.read (x i) ≤ (c j).2.read (x i) + ε := by
    generalize ht : c j = t
    have req := pure j
    rw [ht] at req
    rcases req with q|⟨d,hd,rfl⟩
    · refine Eventually.of_forall fun i => le_trans ?_ (le_add_of_nonneg_right pos.le)
      cases q with
      | forward u => exact (holds (ind i) u).le
      | reverse u => exact (holds (ind i) u).ge
      | inclusion a b u => simpa [x,BoxTree.Poly.read,v,encode_at] using (R i).mono u
    · simpa only [check,Side.poly,x,BoxTree.Poly.read,encode_at,Side.val] using h d hd ε pos
  have f := BoxTree.fromStages (caps e) c x (fun i => encoded_bounds e (R i)) eq
  intro m
  obtain ⟨y,b,u⟩ := f m
  exact ⟨y,b,fun j hj => (u j hj).trans (le_add_of_nonneg_right (by positivity))⟩

theorem sameStages {a b : Term Label n}
    (h : ∀ i, (R i).r a = (R i).r b) (d) (hd : d ∈ same a b) : good R d := by
  intro ε he
  refine Eventually.of_forall fun i => ?_
  rcases hd with rfl|hd
  · simp [Side.val,side,h i,he.le]
  obtain rfl := Set.mem_singleton_iff.mp hd
  simp [Side.val,side,h i,he.le]

theorem massStages {a : Term Label n} {p : ℝ} (hp : 0 ≤ p)
    (h : Tendsto (fun i => (R i).r a) atTop (𝓝 p)) (d) (hd : d ∈ fixMass a p) :
    good R d := by
  intro ε he
  obtain ⟨m,u⟩ := hd
  have cv := h.const_mul (m:ℝ)
  have b := Nat.floor_le (show 0 ≤ (m:ℝ)*p by positivity)
  have c := Nat.lt_floor_add_one ((m:ℝ)*p)
  filter_upwards [Metric.tendsto_nhds.mp cv ε he] with i hi
  rw [Real.dist_eq,abs_lt] at hi
  rcases u with rfl|rfl <;>
    simp only [Side.val,side,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,
      zero_add,add_zero] <;> linarith

def upTo (f : ℕ → ℝ) (b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, f i ≤ b + ε

theorem nearStages {a b : Term Label n} {u v w : ℕ}
    (h : upTo (fun i => |(u:ℝ)*(R i).r a - v*(R i).r b|) w)
    (d) (hd : d ∈ near a b u v w) : good R d := by
  intro ε he
  filter_upwards [h ε he] with i hi
  rw [abs_le] at hi
  rcases hd with rfl|hd
  · simp only [Side.val,side,Nat.cast_zero,add_zero]
    linarith
  obtain rfl := Set.mem_singleton_iff.mp hd
  simp only [Side.val,side,Nat.cast_zero,add_zero]
  linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem interval (h : Moments μ 1) (p q : ℝ) :
    Tendsto (fun i => (row μ (weight i) : Measure ℝ).real (Icc p q))
      atTop (𝓝 (std.real (Icc p q))) := by
  haveI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
  have bd : (normal 1 : Measure ℝ) (frontier (Icc p q)) = 0 := by
    change gaussianReal 0 1 (frontier (Icc p q)) = 0
    by_cases le : p ≤ q
    · rw [frontier_Icc le]
      exact ((Set.finite_singleton q).insert p).measure_zero _
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge le)]
  unfold std
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (harmonicCLT h) bd)

/-- A common total replaces any assumption about the intersection. Its
containing both grids implies a bound on the rank of their sum. -/
structure GateCover (R : ℕ → Rules) (s : Bool) where
  total : ℕ → ℝ
  half : Tendsto total atTop (𝓝 (1/2))
  covers : ∀ m, 0 < m → ∀ i, (R i).r (.join (gateGrid s 1 m) (gateGrid s gate m)) ≤ total i
  lower : ∀ g ∈ ({1,gate} : Set Perm), ∀ m : ℕ, 0 < m →
    upTo (fun i => (m:ℝ)^2 * (total i - (R i).r (gateGrid s g m))) (3+3*m)

theorem GateCover.read {s : Bool} (G : GateCover R s) {m : ℕ} (hm : 0 < m)
    (d) (hd : d ∈ near (intersection s m) (.all 1) (2*m*m) (m*m) (12+12*m)) :
    good R d := by
  apply nearStages _ d hd
  intro ε he
  have ep : 0 < ε / 8 := by positivity
  have v := G.half.const_mul ((m:ℝ)^2)
  filter_upwards [Metric.tendsto_nhds.mp v (ε/8) ep,
    G.lower 1 (by simp) m hm _ ep, G.lower gate (by simp) m hm _ ep] with i hv hl hr
  rw [Real.dist_eq,abs_lt] at hv
  have lo := mul_le_mul_of_nonneg_left (G.covers m hm i) (sq_nonneg (m:ℝ))
  have hi : (R i).r (intersection s m) ≤ G.total i := by
    apply le_trans _ (G.covers m hm i)
    exact (R i).mono fun X => by
      simp only [intersection,Term.eval]
      exact inf_le_left.trans le_sup_left
  have hhi := mul_le_mul_of_nonneg_left hi (sq_nonneg (m:ℝ))
  have eq := congrArg (fun x => (m:ℝ)^2 * x) ((R i).modular (gateGrid s 1 m) (gateGrid s gate m))
  rw [(R i).norm]
  push_cast
  unfold intersection at hhi ⊢
  dsimp only at eq
  rw [abs_le]
  constructor <;> linarith only [hv,hl,hr,lo,hhi,eq,he, Nat.cast_nonneg (α := ℝ) m]

#print axioms ofStages
#print axioms interval
#print axioms GateCover.read
end
end Graviterra.SignedSelection
