import TetraStereo.ZakharovGlue
import TetraStereo.ZakharovExceptional

/-!
# What remains for stabilization in dimension five

The final statement is a conditional reduction. Its hypotheses represent
the lower example, geometric reduction, and data for local matrix checks.
No such hypotheses enter the all-dimensional threshold equivalence.
-/
namespace Zakharov

variable {n m p d : ℕ}

def Recurs (d n : ℕ) : Prop := ∀ M, ∃ p ≥ M, p.Prime ∧ n ∈ wSizes p d
def Stabilizes (d : ℕ) : Prop := ∃ M, ∀ p ≥ M, p.Prime → weak p d = L d

theorem restrict_size (le : m ≤ n) (h : n ∈ wSizes p d) : m ∈ wSizes p d := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin n) by simpa)
  exact ⟨X ∘ f, fun a hz i j => f.injective (hX (f ∘ a) hz i j)⟩

/-- Only the first size above the intrinsic constant matters. -/
theorem stabilizes_iff (d : ℕ) : Stabilizes d ↔ ¬ Recurs d (L d + 1) := by
  constructor
  · rintro ⟨M,hM⟩ recurs
    obtain ⟨p,hp,hprime,hsize⟩ := recurs M
    have h : L d + 1 ≤ weak p d := le_csSup (wBounded hprime d) hsize
    rw [hM p hp hprime] at h
    omega
  · intro hn
    unfold Recurs at hn
    push_neg at hn
    obtain ⟨M,hM⟩ := hn
    obtain ⟨B,hB⟩ := eventual_lower d
    refine ⟨max M B, fun p hp hprime => le_antisymm ?_ (hB _ (by omega) hprime)⟩
    by_contra! h
    exact hM p (by omega) hprime
      (restrict_size (show L d + 1 ≤ weak p d by omega) (weakAttained hprime d))

open Spokes

/-- A possible extension produces three compatible entries in the prepared
matrices. The index is 5 times the lower spoke weight plus the upper one. -/
structure Extension (n m apex : ℕ) (G : Graph) where
  a : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  w : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  total : n=m+apex+a+b+c+x+y+u+v+z+w
  ab : ⟨Index x y, Index u v, r⟩ ∈ G.ab
  bc : ⟨Index u v, Index z w, s⟩ ∈ G.bc
  ca : ⟨Index z w, Index x y, t⟩ ∈ G.ca
  hr : weight a x y u v ≤ r
  hs : weight b u v z w ≤ s
  ht : weight c z w x y ≤ t

theorem Extension.hit {apex : ℕ} {G : Graph} (e : Extension n m apex G)
    (hn : 43 ≤ n) : G.Hit (2*(43-m-apex)) :=
  hit_of_extension hn e.total e.ab e.bc e.ca e.hr e.hs e.ht

/-- The finite input is a family of prepared pair matrices indexed by
the facet mass and opposite weight. -/
abbrev Tables := ℕ → ℕ → Graph → Prop

def Checked (T : Tables) : Prop :=
  ∀ m a G, T m a G →
    (∃ ps, rejects G (2*(43-m-a)) ps = true) ∨
    (m = 19 ∧ a = 0 ∧ G = hard19) ∨ (m = 20 ∧ a = 0 ∧ G = hard20)

theorem Checked.excludes {T : Tables} (ok : Checked T)
    {a : ℕ} {G : Graph} (t : T m a G) (e : Extension n m a G)
    (hn : 43 ≤ n) : False := by
  have hit := e.hit hn
  rcases ok m a G t with ⟨ps,h⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact rejects_sound h hit
  · exact hard19_reject hit
  · exact hard20_reject hit

/-- A simultaneous lift must generate all required rows on the patches
which cover possible comparisons. -/
structure Lift (n : ℕ) where
  X : Configuration (Fin n) 5
  D : BoundedRows (Fin n)
  obstruction : HaarObstruction D
  cover : Covers X D (fun _ => True)

inductive Outcome (n : ℕ) : Prop
  | width (h : n ≤ 2 * L 4)
  | patched (lift : Lift n)
  | third {f g : DiagonalCenters} (u : CornerBlock f) (v : CornerBlock g)
      (shared : f.sum = g.sum) (total : n = u.sum + v.sum + f.sum)
  | tetra (t : Tetrahedron n)

/-- The missing geometric and combinatorial inputs are kept separate.
The second is only needed for the residual tetrahedral cases. -/
def Geometry : Prop :=
  ∀ n, n = L 5 + 1 → Recurs 5 n → 43 ≤ n → Outcome n

def LargeFaces (T : Tables) : Prop :=
  ∀ n, n = L 5 + 1 → Recurs 5 n → 43 ≤ n → n ≤ 45 →
    (∃ t : Tetrahedron n, ∃ i, 19 ≤ (t.f i).val) →
      ∃ m a G, T m a G ∧ Nonempty (Extension n m a G)

theorem residual (h42 : 42 ≤ L 5) (geo : Geometry) (hn : ¬ Stabilizes 5) :
    let n := L 5 + 1
    Recurs 5 n ∧ 43 ≤ n ∧ n ≤ 45 ∧ ∃ t : Tetrahedron n, ∃ i, 19 ≤ (t.f i).val := by
  have recurs := not_not.mp (mt (stabilizes_iff 5).mpr hn)
  have lower : 43 ≤ L 5 + 1 := by omega
  refine ⟨recurs, lower, ?_⟩
  cases geo _ rfl recurs lower with
  | width h =>
    have hstep : 2*L 4 ≤ L 5 := dimension_step 4
    omega
  | patched lift =>
    have ub : L 5 + 1 ≤ L 5 := le_csSup (lBounded 5)
      (show L 5 + 1 ∈ lSizes 5 from ⟨_,glue lift.obstruction lift.cover⟩)
    omega
  | third u v shared total =>
    have := chart_three u v shared
    omega
  | tetra t => exact ⟨t.bound, t, t.large lower⟩

theorem five_of_inputs {T : Tables} (h42 : 42 ≤ L 5) (geo : Geometry)
    (faces : LargeFaces T) (ok : Checked T) : Stabilizes 5 := by
  by_contra hn
  obtain ⟨recurs,lo,hi,t⟩ := residual h42 geo hn
  obtain ⟨_,_,_,ht,⟨e⟩⟩ := faces _ rfl recurs lo hi t
  exact ok.excludes ht e lo

assert_kernel_only Zakharov.stabilizes_iff
assert_kernel_only Zakharov.residual
assert_kernel_only Zakharov.five_of_inputs

end Zakharov
