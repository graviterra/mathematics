import TetraStereo.Combinatorics.BoxTree

/-! The rational approximants converge to a simultaneous real solution.
Neither a computable convergence rate nor exact finite-stage multiplication
is assumed. -/
namespace Graviterra.BoxTree
open Filter Topology RankBranch

/-- The left endpoint of the least admissible word at a given stage.
The window selection uses finite rational arithmetic. -/
def approx (u : Caps) (s : Search) (n i : ℕ) : ℚ := lo u n (s.first n) i

noncomputable section
def lower (u : Caps) (s : Search) (i n : ℕ) : ℝ := lo u n (s.branch n) i
def upper (u : Caps) (s : Search) (i n : ℕ) : ℝ := hi u n (s.branch n) i
def result (u : Caps) (s : Search) (i : ℕ) : ℝ := ⨆ n, lower u s i n

theorem endpoints (u : Caps) (s : Search) (i : ℕ) :
    Tendsto (lower u s i) atTop (𝓝 (result u s i)) ∧
    Tendsto (upper u s i) atTop (𝓝 (result u s i)) := by
  have steps (n : ℕ) : lower u s i n ≤ lower u s i (n+1) ∧
      upper u s i (n+1) ≤ upper u s i n := by
    have h := parent u n (s.branch (n+1)) i
    rw [s.consistent n] at h
    unfold lower upper
    exact_mod_cast h
  have lim₁ := tendsto_atTop_ciSup
    (monotone_nat_of_le_succ (fun n => (steps n).1))
    (show BddAbove (Set.range (lower u s i)) from by
      refine ⟨(u i : ℝ), ?_⟩
      rintro _ ⟨n,rfl⟩
      obtain ⟨_,b,c⟩ := bounds u n (s.branch n) i
      unfold lower
      exact_mod_cast b.trans c)
  have lim₂ := tendsto_atTop_ciInf
    (antitone_nat_of_succ_le (fun n => (steps n).2))
    (show BddBelow (Set.range (upper u s i)) from by
      refine ⟨0, ?_⟩
      rintro _ ⟨n,rfl⟩
      obtain ⟨a,b,_⟩ := bounds u n (s.branch n) i
      unfold upper
      exact_mod_cast a.trans b)
  have seq : Tendsto (position i) atTop atTop :=
    tendsto_atTop_mono (right_le_position i) tendsto_id
  have eq : 2 * ((⨅ n, upper u s i n) - (⨆ n, lower u s i n)) =
      (⨅ n, upper u s i n) - (⨆ n, lower u s i n) := by
    have ht := ((lim₂.sub lim₁).comp ((tendsto_add_atTop_nat 1).comp seq)).const_mul 2
    refine tendsto_nhds_unique (ht.congr' ?_) ((lim₂.sub lim₁).comp seq)
    refine Eventually.of_forall fun n => ?_
    have hh := halves u (position i n) (s.branch (position i n + 1)) i (by simp)
    rw [s.consistent] at hh
    simp only [Function.comp_apply, lower, upper]
    exact_mod_cast hh
  have same : (⨅ n, upper u s i n) = ⨆ n, lower u s i n := by linarith
  rw [same] at lim₂
  exact ⟨lim₁,lim₂⟩

theorem nested (u : Caps) (k w n i : ℕ) :
    lo u k (trim n w) i ≤ lo u (k+n) w i ∧
    hi u (k+n) w i ≤ hi u k (trim n w) i := by
  induction n generalizing w with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    have a := ih (w/2)
    have b := parent u (k+n) w i
    exact ⟨a.1.trans b.1,b.2.trans a.2⟩

theorem trapped (u : Caps) (s : Search) (i k : ℕ) :
    ∀ᶠ n in atTop, lower u s i k ≤ (approx u s n i : ℝ) ∧
      (approx u s n i : ℝ) ≤ upper u s i k := by
  obtain ⟨N,hN⟩ := s.stabilizes k
  filter_upwards [eventually_ge_atTop (k+N)] with n h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  have front : trim m (s.first (k+m)) = s.branch k := hN m (by omega)
  have h₁ := nested u k (s.first (k+m)) m i
  rw [front] at h₁
  have h₂ := (bounds u (k+m) (s.first (k+m)) i).2.1
  unfold lower upper approx
  exact_mod_cast And.intro h₁.1 (h₂.trans h₁.2)

theorem converges (u : Caps) (s : Search) (i : ℕ) :
    Tendsto (fun n => (approx u s n i : ℝ)) atTop (𝓝 (result u s i)) := by
  obtain ⟨a,b⟩ := endpoints u s i
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨k,hk⟩ := (a.eventually (lt_mem_nhds hx)).exists
    filter_upwards [trapped u s i k] with n h
    exact lt_of_lt_of_le hk h.1
  · obtain ⟨k,hk⟩ := (b.eventually (gt_mem_nhds hx)).exists
    filter_upwards [trapped u s i k] with n h
    exact lt_of_le_of_lt h.2 hk

theorem Poly.limit (p : Poly) (x : ℕ → Table) (y : Table)
    (h : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))) :
    Tendsto (fun n => p.read (x n)) atTop (𝓝 (p.read y)) := by
  induction p with
  | num => exact tendsto_const_nhds
  | var i => exact h i
  | plus p q hp hq => exact hp.add hq
  | times p q hp hq => exact hp.mul hq

def chosen (u : Caps) (c : Tests) (hf : Feasible u c) := result u (tree u c hf)

def Solution (u : Caps) (c : Tests) (x : Table) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ u i) ∧
    ∀ j, (c j).1.read x ≤ (c j).2.read x

theorem ofLevels (u : Caps) (c : Tests) (h : ∀ n, alive u c n) :
    Solution u c (result u (fromLevels u c h)) := by
  let s := fromLevels u c h
  have lim := endpoints u s
  constructor
  · intro i
    have h := lim i
    constructor
    · apply ge_of_tendsto h.1
      refine Eventually.of_forall fun n => ?_
      unfold lower
      exact_mod_cast (bounds u n (s.branch n) i).1
    · apply le_of_tendsto h.2
      refine Eventually.of_forall fun n => ?_
      unfold upper
      exact_mod_cast (bounds u n (s.branch n) i).2.2
  · intro j
    have a := Poly.limit (c j).1 (fun n i => lower u s i n) (result u s) (fun i => (lim i).1)
    have b := Poly.limit (c j).2 (fun n i => upper u s i n) (result u s) (fun i => (lim i).2)
    apply le_of_tendsto_of_tendsto a b
    filter_upwards [eventually_gt_atTop j] with n hn
    have h : passes u c n (s.branch n) := by
      have hh : ok u c n (s.branch n) := s.survives n
      cases n with
      | zero => omega
      | succ n => exact hh.2.1
    have m := (Rat.cast_le (K := ℝ)).mpr (h j hn)
    rw [Poly.cast, Poly.cast] at m
    exact m

/-- Either there is one exact table, or a finite depth refutes every
box using rational tests. -/
theorem complete (u : Caps) (c : Tests) :
    (∃ x, Solution u c x) ↔ ∀ n, alive u c n := by
  constructor
  · rintro ⟨x,b,h⟩
    exact survives u c (fun _ => ⟨x,b,fun j _ => h j⟩)
  · intro h
    exact ⟨_,ofLevels u c h⟩

/-- Every finite list may have a different witness. All the infinitely many
tests hold together for the specific solution obtained by the search. -/
theorem solves (u : Caps) (c : Tests) (hf : Feasible u c) :
    Solution u c (chosen u c hf) := ofLevels u c (survives u c hf)

/-- Two inequalities for each declared disjoint box, indexed by the
three coordinates (first rank, second rank, box rank). -/
def encodesProduct (c : Tests) (a b d : ℕ) : Prop :=
  (∃ j, c j = (.var d, .times (.var a) (.var b))) ∧
  (∃ k, c k = (.times (.var a) (.var b), .var d))

theorem exactProduct (u : Caps) (c : Tests) (hf : Feasible u c)
    {a b d : ℕ} (h : encodesProduct c a b d) :
    chosen u c hf d = chosen u c hf a * chosen u c hf b := by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := h
  have h₁ := (solves u c hf).2 j
  have h₂ := (solves u c hf).2 k
  rw [hj] at h₁
  rw [hk] at h₂
  exact le_antisymm h₁ h₂

end
#print axioms endpoints
#print axioms converges
#print axioms complete
#print axioms solves
#print axioms exactProduct
end Graviterra.BoxTree
