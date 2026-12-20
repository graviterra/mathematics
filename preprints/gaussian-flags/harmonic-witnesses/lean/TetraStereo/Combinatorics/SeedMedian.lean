import TetraStereo.Combinatorics.SeedError

/-! Both finite median grids inherit the quantitative lower bound
from one three-axis grid, including the relabelled grid. -/
namespace Graviterra.Seed
open RankForcing RankForcing.Table SignedOrbit SignedSelection BoxTerms CopyGrid
  Harmonic MeasureTheory Set
noncomputable section
variable {R : ℕ → Rules} {μ : Bool → Measure ℝ} [∀ s, IsProbabilityMeasure (μ s)]

structure Rows (R : ℕ → Rules) (μ : Bool → Measure ℝ) [∀ s, IsProbabilityMeasure (μ s)] : Prop where
  moments : ∀ s, Moments (μ s) 1
  boxes : ∀ i, Independent disjointBoxes (R i)
  action : ∀ i g, rename g ∈ Term.rankPermutations (R i)
  nested : ∀ i g j s p q, p ≤ q →
    (R i).r (.meet (cut g j s q) (cut g j s p)) = (R i).r (cut g j s q)
  marginal : ∀ i g j s p, (R i).r (cut g j s p) =
    (rowLaw (μ s) i).real (Ici (p:ℝ))

def three (s : Bool) (j : Fin 3) := cut 1 j.val s

def Rows.triple (h : Rows R μ) (s : Bool) (i : ℕ) :
    Axes (R i) (rowLaw (μ s) i) (three s) where
  ind := h.boxes i
  supp j := {j.val}
  dis := by
    intro a b ne
    exact Finset.disjoint_singleton_left.mpr (fun e => ne (Fin.ext (Finset.mem_singleton.mp e)))
  owns := by
    intro j p
    unfold three cut
    rw [rename_one]
    exact mark_supported (Finset.mem_singleton_self _) _ _
  nest j := h.nested i 1 j.val s
  mass j := h.marginal i 1 j.val s

lemma renameMesh (g : Perm) (f : ℤ → Term Label 1) (ks : List ℤ) :
    Term.rename (rename g) (meshJoin f ks) =
      meshJoin (fun j => Term.rename (rename g) (f j)) ks := by
  induction ks <;> simp only [meshJoin,Term.rename, *]

lemma renameGate (g : Perm) (s : Bool) (m : ℕ) :
    Term.rename (rename g) (gateGrid s 1 m) = gateGrid s g m := by
  unfold gateGrid GateLimit.grid cut
  simp only [renameMesh,apply_ite (Term.rename (rename g)),Term.rename,rename_one,
    Equiv.Perm.one_apply]

lemma sameMesh (X : Term.Test Label) (f h : ℤ → Term Label 1) (ks : List ℤ)
    (u : ∀ i, Term.eval X (f i) = Term.eval X (h i)) :
    Term.eval X (meshJoin f ks) = Term.eval X (meshJoin h ks) := by
  induction ks <;> simp only [meshJoin,Term.eval, *]

lemma sameThree (X : Term.Test Label) (s : Bool) (m : ℕ) :
    Term.eval X (grid m (List.ofFn (three s)) 0) = Term.eval X (gateGrid s 1 m) := by
  rw [show List.ofFn (three s) = [cut 1 0 s,cut 1 1 s,cut 1 2 s] by rfl]
  unfold grid gateGrid GateLimit.grid
  simp only [walk, zero_add]
  apply sameMesh
  intro i
  apply sameMesh
  intro j
  apply sameMesh
  intro k
  have e (q : ℕ) (v : ℚ) : pass q 0 v = true ↔ 0 ≤ v := by simp [pass_iff]
  simp only [e]
  split <;> simp [Term.eval,inf_assoc]

lemma Rows.gateRank (h : Rows R μ) (i : ℕ) (s : Bool) (g : Perm) (m : ℕ) :
    (R i).r (gateGrid s g m) = (R i).r (grid m (List.ofFn (three s)) 0) := by
  rw [← renameGate, RankAction.rename_rank (R := R i) ⟨_,h.action i g⟩]
  exact le_antisymm ((R i).mono (fun X => (sameThree X s m).ge))
    ((R i).mono (fun X => (sameThree X s m).le))

def Rows.gates (h : Rows R μ) (s : Bool)
    (cover : ∀ m, 0 < m → ∀ i, (R i).r (.join (gateGrid s 1 m) (gateGrid s gate m)) ≤
      (ensemble (μ s) i 3).real (upper 3 0)) : GateCover R s where
  total i := (ensemble (μ s) i 3).real (upper 3 0)
  half := by
    simp_rw [upperTail]
    exact medianThree (h.moments s) one_ne_zero
  covers := cover
  lower := by
    intro g _ m hm
    simp_rw [h.gateRank]
    simpa [mul_add] using error (h.moments s) (by decide : 0 < (3:ℕ)) hm 0 (h.triple s)

#print axioms sameThree
#print axioms Rows.gates
end
end Graviterra.Seed
