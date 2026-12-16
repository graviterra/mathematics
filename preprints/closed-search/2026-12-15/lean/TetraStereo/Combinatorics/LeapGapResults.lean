import TetraStereo.Combinatorics.LeapGapSearch

/-!
# A uniform explicit gap for the integer comparison search

Unconditional results include the complete comparison search on the
two poles and all independent plane-pair branches, the common strict
slack argument, and witness restoration. For the final equivalence of
geometric feasibility, ClosedSearch is an explicit hypothesis. It asks
for soundness and completeness of the closed geometric search on the
stated interval. No identification with an external solver is assumed.
-/
namespace TetraStereo.Combinatorics.Gap
noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def Unit (m : Point) := m.1^2 + m.2.1^2 + m.2.2^2 = 1

namespace Plane

def projection (a : Plane) (m : Point) :=
  (a.n.x:ℝ)*m.1 + (a.n.y:ℝ)*m.2.1 + (a.n.z:ℝ)*m.2.2

def Original (a : Plane) (m : Point) :=
  if a.moving then √(a.R:ℝ) < a.projection m
  else (side a.positive:ℝ)*√(a.R:ℝ) ≤ a.projection m

def Tight (a : Plane) (e : ℝ) (m : Point) :=
  (side a.positive:ℝ)*√(a.offset e) ≤ a.projection m

variable {a : Plane} {m : Point} {e H : ℝ}

theorem restore (h : a.Bounded H) (he : 0 < e) (ht : a.Tight e m) : a.Original m := by
  by_cases k : a.moving = true
  · simp only [Tight,offset,k,h.sign k,side,if_true,Int.cast_one,one_mul] at ht
    rw [Original,if_pos k]
    exact (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (lt_add_of_pos_right _ he)).trans_le ht
  simpa only [Original,Tight,offset,if_neg k,add_zero] using ht

theorem slack (h : a.Bounded H) (ok : a.Original m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ → a.Tight e m := by
  by_cases k : a.moving = true
  · rw [Original,if_pos k] at ok
    have pos := (Real.sqrt_nonneg _).trans_lt ok
    refine ⟨a.projection m ^ 2 - (a.R:ℝ),sub_pos.mpr ((Real.sqrt_lt' pos).mp ok),
      fun e _ le => ?_⟩
    simp only [Tight,offset,k,h.sign k,side,if_true,Int.cast_one,one_mul]
    exact Real.sqrt_le_iff.mpr ⟨pos.le,by linarith⟩
  refine ⟨1,zero_lt_one,fun e _ _ => ?_⟩
  simpa only [Original,Tight,offset,if_neg k,add_zero] using ok

end Plane

def Original (xs : List Plane) (m : Point) :=
  Unit m ∧ ∀ a ∈ xs, Plane.Original a m

def Tight (xs : List Plane) (e : ℝ) (m : Point) :=
  Unit m ∧ ∀ a ∈ xs, Plane.Tight a e m

variable {xs : List Plane} {N : ℕ} {H e : ℝ} {m : Point}

theorem restore (h : RowsBounded xs H) (he : 0 < e) (hm : Tight xs e m) :
    Original xs m :=
  ⟨hm.1,fun a ha => Plane.restore (h.2 a ha) he (hm.2 a ha)⟩

theorem slack (h : RowsBounded xs H) (hm : Original xs m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ → Tight xs e m := by
  induction xs with
  | nil => exact ⟨1,zero_lt_one,fun _ _ _ => ⟨hm.1,by simp⟩⟩
  | cons a xs ih =>
    obtain ⟨hu,ha,hx⟩ := (show Unit m ∧ a.Original m ∧ ∀ b ∈ xs, Plane.Original b m by
      simpa only [Original,List.forall_mem_cons] using hm)
    obtain ⟨hh,hb,ht⟩ := (show 1 ≤ H ∧ a.Bounded H ∧ ∀ b ∈ xs, Plane.Bounded b H by
      simpa only [RowsBounded,List.forall_mem_cons] using h)
    obtain ⟨r,hr,t⟩ := ih ⟨hh,ht⟩ ⟨hu,hx⟩
    obtain ⟨s,hs,u⟩ := Plane.slack hb ha
    refine ⟨min r s,lt_min hr hs,fun e he le => ⟨hu,?_⟩⟩
    rw [List.forall_mem_cons]
    exact ⟨u e he (le.trans (min_le_right _ _)),(t e he (le.trans (min_le_left _ _))).2⟩

/-- Geometric premise only. There are no open comparisons in this premise. -/
def ClosedSearch (xs : List Plane) (N : ℕ) :=
  ∀ e : ℝ, 0 < e → e < 1 / budget (scale N) →
    ((∃ m, Tight xs e m) ↔ Search xs e)

/-- The quantitative result that does not require geometric coverage.
Every comparison, including equality, agrees at the explicit rational. -/
theorem comparisons (h : RowsBounded xs N) (he : 0 < e)
    (hu : e < 1 / budget (scale N)) :
    (Search xs e ↔ Search xs (epsilon N)) ∧
    (∀ s, ∀ a ∈ xs, Same (Plane.pole a s e) (Plane.pole a s (epsilon N))) ∧
    ∀ p, Candidate xs p → Same (p.nested e) (p.nested (epsilon N)) ∧
      (0 ≤ p.nested e → ∀ s, ∀ a ∈ xs,
        Same ((p.test s a).result e) ((p.test s a).result (epsilon N))) := by
  obtain ⟨hp,hq⟩ := epsilon_bounds h.1
  have i : Inside (scale N) e (epsilon N) := ⟨scale_ge h.1,he,hu,hp,hq⟩
  exact ⟨search_iff h i,fun s a ha => (h.2 a ha).pole h.1 i s,(preserve h i).2⟩

/-- The strict system reduces to one closed search, assuming geometric
coverage for feasible closed systems and soundness at the chosen gap. -/
theorem explicit_gap (h : RowsBounded xs N) (hc : ClosedSearch xs N) :
    ((∃ m, Original xs m) ↔ ∃ m, Tight xs (epsilon N) m) ∧
    ((∃ m, Original xs m) ↔ Search xs (epsilon N)) ∧
    (∀ m, Tight xs (epsilon N) m → Original xs m) := by
  obtain ⟨hp,hq⟩ := epsilon_bounds h.1
  have eq := hc _ hp hq
  have fwd : (∃ m, Original xs m) → Search xs (epsilon N) := by
    rintro ⟨x,hx⟩
    obtain ⟨δ,hδ,k⟩ := slack h hx
    let u := min δ (epsilon N:ℝ)
    have pos : 0 < u := lt_min hδ hp
    have less : u < 1 / budget (scale N) := (min_le_right _ _).trans_lt hq
    exact (at_epsilon h pos less).mp ((hc u pos less).mp
      ⟨x,k u pos (min_le_left _ _)⟩)
  have back : (∃ m, Tight xs (epsilon N) m) → ∃ m, Original xs m :=
    fun ⟨x,hx⟩ => ⟨x,restore h hp hx⟩
  exact ⟨⟨fun ok => eq.mpr (fwd ok),back⟩,⟨fwd,fun yes => back (eq.mpr yes)⟩,
    fun _ => restore h hp⟩

assert_kernel_only Coeff.same
assert_kernel_only Mass.same
assert_kernel_only Test.Small.disc_pq
assert_kernel_only Test.Small.result_same
assert_kernel_only Pair.Bounded.test
assert_kernel_only comparisons
assert_kernel_only slack
assert_kernel_only restore
assert_kernel_only explicit_gap
end
end TetraStereo.Combinatorics.Gap
