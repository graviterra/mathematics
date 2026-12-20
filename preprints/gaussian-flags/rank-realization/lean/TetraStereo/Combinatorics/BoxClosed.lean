import TetraStereo.Combinatorics.BoxLimit

/-! The branch construction works with general closed tests if a box
oracle is allowed. For rational polynomial tests the executable search
already works from *approximate* feasibility of the finite fragments. -/

namespace Graviterra.BoxTree
open Filter Topology RankBranch
noncomputable section

def Bounded (u : Caps) (x : Table) := ∀ i, 0 ≤ x i ∧ x i ≤ u i

def Within (u : Caps) (n w : ℕ) (x : Table) :=
  ∀ i, (lo u n w i : ℝ) ≤ x i ∧ x i ≤ hi u n w i

/-- Finite satisfiability for a family of closed tests. -/
def Compatible (u : Caps) (C : ℕ → Set Table) :=
  ∀ n, ∃ x : Table, Bounded u x ∧ ∀ j < n, x ∈ C j

open Classical in
/-- This general oracle can use excluded middle. For polynomial
tests use BoxTree.tree, whose checks are entirely rational. -/
def oracle (u : Caps) (C : ℕ → Set Table) (h : Compatible u C) : Search where
  ok n w := w < 2^n ∧ ∃ x, Within u n w x ∧ ∀ j < n, x ∈ C j
  test := fun _ => inferInstance
  bound := fun t => t.1
  parent := by
    rintro n w ⟨b,x,p,hx⟩
    rw [pow_succ] at b
    refine ⟨by omega, x, fun i => ?_, fun j hj => hx j (by omega)⟩
    have step := parent u n w i
    have l : (lo u n (w/2) i : ℝ) ≤ lo u (n+1) w i := by exact_mod_cast step.1
    have r : (hi u (n+1) w i : ℝ) ≤ hi u n (w/2) i := by exact_mod_cast step.2
    exact ⟨l.trans (p i).1,(p i).2.trans r⟩
  feasible n := by
    obtain ⟨x,hx,good⟩ := h n
    obtain ⟨w,b,p⟩ := encloses u x hx n
    exact ⟨w,b,x,p,good⟩

theorem boundedResult (u : Caps) (s : Search) : Bounded u (result u s) := by
  intro i
  obtain ⟨a,b⟩ := endpoints u s i
  constructor
  · apply ge_of_tendsto a
    refine Eventually.of_forall fun n => ?_
    unfold lower
    exact_mod_cast (bounds u n (s.branch n) i).1
  · apply le_of_tendsto b
    refine Eventually.of_forall fun n => ?_
    unfold upper
    exact_mod_cast (bounds u n (s.branch n) i).2.2

/-- The selected branch realizes every closed constraint simultaneously.
The approximants need not themselves pass a single test. -/
theorem allClosed (u : Caps) (C : ℕ → Set Table)
    (hc : ∀ j, IsClosed (C j)) (h : Compatible u C) :
    Bounded u (result u (oracle u C h)) ∧ ∀ j, result u (oracle u C h) ∈ C j := by
  let s := oracle u C h
  have w (n : ℕ) : ∃ x, Within u n (s.branch n) x ∧ ∀ j < n, x ∈ C j :=
    (s.survives n).2
  choose x box pass using w
  have lim : Tendsto x atTop (𝓝 (result u s)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    exact (endpoints u s i).1.squeeze (endpoints u s i).2
      (fun n => (box n i).1) (fun n => (box n i).2)
  refine ⟨boundedResult u s, fun j => (hc j).mem_of_tendsto lim ?_⟩
  filter_upwards [eventually_gt_atTop j] with n hn
  exact pass n j hn

end

/-- For each n, the first n constraints need only hold to tolerance
1/(n+1). The witnesses may be unrelated at different n. -/
def Approximate (u : Caps) (c : Tests) : Prop :=
  ∀ n, ∃ x : Table, Bounded u x ∧ ∀ j < n,
    (c j).1.read x ≤ (c j).2.read x + 1/((n:ℝ)+1)

/-- Rational polynomial inequalities with diminishing additive tolerance. -/
def relaxed (c : Tests) (n : ℕ) : Poly × Poly :=
  let j := (diagonal n).1
  let t := Poly.num ((diagonal n).2 + 1)
  (.times t (c j).1, .plus (.times t (c j).2) (.num 1))

theorem relaxed_iff (c : Tests) (n : ℕ) (x : Table) :
    (relaxed c n).1.read x ≤ (relaxed c n).2.read x ↔
      (c (diagonal n).1).1.read x ≤
        (c (diagonal n).1).2.read x + 1 / (((diagonal n).2 : ℝ) + 1) := by
  simp only [relaxed, Poly.read, Nat.cast_add, Nat.cast_one]
  rw [← sub_le_iff_le_add', ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  constructor <;> intro e <;> linarith

theorem relaxFeasible (u : Caps) (c : Tests) (h : Approximate u c) :
    Feasible u (relaxed c) := by
  intro n
  obtain ⟨x,b,hx⟩ := h n
  refine ⟨x,b,fun j hj => (relaxed_iff c j x).2 ?_⟩
  have h₁ := (diagonal_left_le j).trans_lt hj
  have h₂ := (diagonal_right_le j).trans hj.le
  apply (hx _ h₁).trans
  have le : ((diagonal j).2 : ℝ) ≤ n := by exact_mod_cast h₂
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by linarith))

/-- Finite numerical approximations with arbitrary precision guarantee exact
simultaneous solvability. The limiting solution is obtained from rationals
by the same prefix procedure as for the unrelaxed system. -/
theorem exactOfApprox (u : Caps) (c : Tests) (h : Approximate u c) :
    Feasible u c := by
  let x := chosen u (relaxed c) (relaxFeasible u c h)
  obtain ⟨b,sat⟩ := solves u (relaxed c) (relaxFeasible u c h)
  have allTests (j : ℕ) : (c j).1.read x ≤ (c j).2.read x := by
    have lim : Tendsto (fun k : ℕ => (c j).2.read x + 1 / ((k:ℝ) + 1))
        atTop (𝓝 ((c j).2.read x)) := by
      simpa using (tendsto_const_nhds (x := (c j).2.read x) (f := atTop (α := ℕ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply ge_of_tendsto lim
    refine Eventually.of_forall fun k => ?_
    simpa only [diagonal_position] using
      (relaxed_iff c (position j k) x).1 (sat (position j k))
  exact fun _ => ⟨x,b,fun j _ => allTests j⟩

theorem independentOfApprox (u : Caps) (c : Tests) (h : Approximate u c)
    {a b d : ℕ} (box : encodesProduct c a b d) :
    let r := chosen u c (exactOfApprox u c h)
    r d = r a * r b :=
  exactProduct u c (exactOfApprox u c h) box

/-- A sequence of tables need not converge, even on a single coordinate.
It suffices for each fixed defect to be eventually below every positive
tolerance. Individual tests can have unrelated rates. -/
theorem fromStages (u : Caps) (c : Tests) (x : ℕ → Table)
    (bounds : ∀ n, Bounded u (x n))
    (asymptotic : ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (c j).1.read (x n) ≤ (c j).2.read (x n) + ε) :
    Feasible u c := by
  apply exactOfApprox
  intro m
  have h : ∀ᶠ n in atTop, ∀ j ∈ Finset.range m,
      (c j).1.read (x n) ≤ (c j).2.read (x n) + 1/((m : ℝ) + 1) :=
    (eventually_all_finset _).2 (fun j _ => asymptotic j _ (by positivity))
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨x n,bounds n,fun j hj => hn j (Finset.mem_range.mpr hj)⟩

/-- Failure of exact consistency has a finite certificate: for some n
every bounded table violates at least one of the first n inequalities by
strictly more than 1/(n+1). -/
theorem robustRefutation (u : Caps) (c : Tests) :
    (¬ ∃ x, Solution u c x) ↔
    ∃ n, ∀ x : Table, Bounded u x → ∃ j < n,
      (c j).2.read x + 1/((n : ℝ) + 1) < (c j).1.read x := by
  have equiv : (∃ x, Solution u c x) ↔ Approximate u c := by
    constructor
    · rintro ⟨x,b,h⟩ n
      refine ⟨x,b,fun j _ => ?_⟩
      exact (h j).trans (le_add_of_nonneg_right (by positivity))
    · intro ha
      exact ⟨_,solves u c (exactOfApprox u c ha)⟩
  rw [equiv]
  unfold Approximate
  push Not
  rfl

#print axioms allClosed
#print axioms exactOfApprox
#print axioms independentOfApprox
#print axioms fromStages
#print axioms robustRefutation
end Graviterra.BoxTree
