import TetraStereo.Combinatorics.UniversalOrbitRingSharpGap

/-! # Recovering every double bond from the closest points of disjoint bonds

The domain below uses only the embedded graph with edges of nonzero order.
The minimum is sharp for every nonempty chain. Its full locus is exactly
the set of endpoint pairs of the double bonds, in both orientations.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip
noncomputable section

variable {n : ℕ} {x y : V}

/-- Points on closed straight edges with disjoint vertex sets. -/
def Separate (n : ℕ) (x y : V) :=
  ∃ a b c d : Address n, bond a b ≠ 0 ∧ bond c d ≠ 0 ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    x ∈ segment ℝ (point a) (point b) ∧ y ∈ segment ℝ (point c) (point d)

theorem Separate.symm (h : Separate n x y) : Separate n y x := by
  obtain ⟨a,b,c,d,p,q,r,s,t,u,v,w⟩ := h
  exact ⟨c,d,a,b,q,p,r.symm,t.symm,s.symm,u.symm,w,v⟩

theorem Separate.gap (h : Separate n x y) :
    minimumSq ≤ dist x y^2 ∧ (dist x y^2 = minimumSq → DoubleEnds n x y) := by
  obtain ⟨_,_,_,_,ab,cd,ac,ad,bc,bd,hx,hy⟩ := h
  exact sharp_gap ab cd ac ad bc bd hx hy

/-- The two C–H bonds incident to an alkene supply the witnessing pair. -/
theorem probe_separate (k : Fin n) (i : Fin 3) :
    Separate n (point (probe k i).a) (point (probe k i).b) := by
  have distinct : ∀ j : Fin 3, let s := site j
      s.a ≠ s.b ∧ s.a ≠ s.r₁ ∧ s.l₁ ≠ s.b ∧ s.l₁ ≠ s.r₁ := by decide +kernel
  obtain ⟨e,f,g,h⟩ := distinct i
  obtain ⟨_,_,u,_,v⟩ := probe_topology k i
  refine ⟨(probe k i).a,(probe k i).l₁,(probe k i).b,(probe k i).r₁,
    by rw [u]; decide,by rw [v]; decide,?_,?_,?_,?_,left_mem_segment _ _ _,left_mem_segment _ _ _⟩
  · exact fun t => e (congrArg (fun z : Address n => z.2.val) t)
  · exact fun t => f (congrArg (fun z : Address n => z.2.val) t)
  · exact fun t => g (congrArg (fun z : Address n => z.2.val) t)
  exact fun t => h (congrArg (fun z : Address n => z.2.val) t)

theorem DoubleEnds.realize (h : DoubleEnds n x y) :
    Separate n x y ∧ dist x y^2 = minimumSq := by
  obtain ⟨a,b,e,rfl,rfl⟩ := h
  refine ⟨?_,double_sq e⟩
  obtain ⟨u,h,_⟩ := double_iff.mp e
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact probe_separate _ _
  exact (probe_separate _ _).symm

theorem minimum_distance (hn : 0 < n) :
    IsLeast {d : ℝ | ∃ x y, Separate n x y ∧ dist x y = d} (Real.sqrt minimumSq) := by
  constructor
  · let k : Fin n := ⟨0,hn⟩
    refine ⟨_,_,probe_separate k 0,?_⟩
    rw [← probe_sq k 0,Real.sqrt_sq dist_nonneg]
  rintro _ ⟨x,y,h,rfl⟩
  exact (Real.sqrt_le_iff).mpr ⟨dist_nonneg,h.gap.1⟩

/-- An intrinsic test on the unweighted straight-line graph. -/
def Closest (n : ℕ) (x y : V) :=
  Separate n x y ∧ ∀ u v : V, Separate n u v → dist x y ≤ dist u v

theorem closest_iff : Closest n x y ↔ DoubleEnds n x y := by
  constructor
  · rintro ⟨h,least⟩
    apply h.gap.2
    apply le_antisymm _ h.gap.1
    obtain ⟨a,_,_,_,_⟩ := h
    rw [← probe_sq a.1 0]
    exact pow_le_pow_left₀ dist_nonneg (least _ _ (probe_separate a.1 0)) 2
  intro h
  refine ⟨h.realize.1,fun u v sep => ?_⟩
  apply le_of_sq_le_sq _ dist_nonneg
  rw [h.realize.2]
  exact sep.gap.1

/-- Reconstruction requires only the positions, the graph with bond
multiplicities erased, and global minimization over disjoint edges. -/
theorem recover_order {a b : Address n} (ha : Present a) (hb : Present b) :
    Closest n (point a) (point b) ↔ bond a b = 2 := by
  rw [closest_iff]
  constructor
  · rintro ⟨u,v,h,p,q⟩
    obtain ⟨hu,hv,_⟩ := endpoints (a := u) (b := v) (by omega)
    have e : (⟨a,ha⟩ : {t : Address n // Present t}) = ⟨u,hu⟩ := injective n p
    have f : (⟨b,hb⟩ : {t : Address n // Present t}) = ⟨v,hv⟩ := injective n q
    have ea : a = u := congrArg Subtype.val e
    have eb : b = v := congrArg Subtype.val f
    rw [ea,eb]
    exact h
  exact fun h => ⟨a,b,h,rfl,rfl⟩

assert_kernel_only probe_separate
assert_kernel_only DoubleEnds.realize
assert_kernel_only minimum_distance
assert_kernel_only closest_iff
assert_kernel_only recover_order
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
