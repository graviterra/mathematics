import TetraStereo.Combinatorics.FreshBlocks

/-! Separate each positive directed gap using a generic tuple on its own
block. The resulting order test is on actual subspaces of a rational vector
space, simultaneous in every arity. -/
namespace Graviterra.RankForcing
open RationalPoints Filter
noncomputable section
open Classical
variable {I J : Type} {C W : Type*} [Lattice C] [OrderTop C]
    [AddCommGroup W] [Module ℚ W] {m n : ℕ}
    {K : Cylinders C (Values J W)}

/-- Raw relations with finite codimension tests. The two numerical rules
are the rank formula on a coordinate block and contraction by substitution. -/
structure Language (U : ℕ → Type) {J : Type} {C W : Type*} [Lattice C] [OrderTop C]
    [AddCommGroup W] [Module ℚ W] (K : Cylinders C (Values J W)) where
  raw : ∀ {n}, U n → Rel W n
  rank : ∀ {n}, U n → ℝ
  meet : ∀ {n}, U n → U n → U n
  meetOk : ∀ {n} (A B : U n), raw (meet A B) = raw A ⊓ raw B
  label : (Σ n, U n) ↪ J
  cyl : ∀ {n}, U n → (Fin n → Vars J) → C
  mem : ∀ {n} (A : U n) x w, w ∈ K.sub (cyl A x) ↔ ev w ∘ x ∈ raw A
  size : ∀ {n} (A : U n) j, K.h (cyl A (block 0 j n)) = n - rank A
  contract : ∀ {n} (A B : U n) x,
    K.cost.gap (cyl A x) (cyl B x) ≤ rank A - rank (meet A B)

namespace Language
variable {U : ℕ → Type} (L : Language U K)
def generic (A : U n) := block 0 (L.label ⟨n,A⟩) n
def mark (a : Σ n, U n) := L.cyl a.2 (L.generic a.2)

def start : Requests.Start K where
  base :=
    { mem := fun c => ∃ s : Finset (Σ n, U n), c = s.inf L.mark
      empty := ⟨∅, by simp⟩
      pair := by
        rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
        exact ⟨s ∪ t, by rw [Finset.inf_union]⟩ }
  free := by
    rintro a ⟨s,rfl⟩ d i w hw
    apply (K.meetFin s _ _).mpr
    intro j _
    apply (L.mem _ _ _).mpr
    rw [show ev w ∘ L.generic j.2 = 0 from other hw (Or.inl (Nat.succ_ne_zero _).symm)]
    exact (L.raw _).zero_mem

theorem cylinderMeet (A B : U n) (x) :
    L.cyl (L.meet A B) x = L.cyl A x ⊓ L.cyl B x := by
  apply K.sub.injective
  rw [K.inf]
  ext w
  simp only [L.mem,L.meetOk,Submodule.mem_inf]

/-- Removing the distinguished block makes all the other initial
conditions independent of the test, even when they have positive cost. -/
lemma full (A X : U n) (s : Finset (Σ n, U n)) (ha : ⟨n,A⟩ ∉ s) :
    s.inf L.mark ⊔ L.cyl X (L.generic A) = ⊤ := by
  apply K.sub.injective
  rw [K.sup,K.top]
  apply top_unique
  intro w _
  obtain ⟨v,hv,hw⟩ := replaceBlock w 0 (L.label ⟨n,A⟩) (0 : Fin n → W)
  refine Submodule.mem_sup.mpr ⟨w-v,?_,v,(L.mem _ _ _).mpr ?_,sub_add_cancel _ _⟩
  · apply (K.meetFin s _ _).mpr
    intro j hj
    have ne : L.label j ≠ L.label ⟨n,A⟩ := by
      intro e
      have := L.label.injective e
      exact ha (this ▸ hj)
    apply (L.mem _ _ _).mpr
    rw [show ev (w-v) ∘ L.generic j.2 = 0 from other hw (Or.inr ne)]
    exact (L.raw _).zero_mem
  · rw [show ev v ∘ L.generic A = 0 from hv]
    exact (L.raw X).zero_mem

theorem lower (A B : U n) (a : C) (ha : L.start.base.mem a) :
    L.rank A - L.rank (L.meet A B) ≤ K.cost.gap a (L.cyl B (L.generic A)) := by
  obtain ⟨s,rfl⟩ := ha
  let i : Σ n, U n := ⟨n,A⟩
  let t := s.erase i
  have ne : i ∉ t := Finset.notMem_erase i s
  have le : t.inf L.mark ⊓ L.cyl A (L.generic A) ≤ s.inf L.mark := by
    apply Finset.le_inf
    intro b hb
    by_cases e : b = i
    · subst b; exact inf_le_right
    · exact inf_le_left.trans (Finset.inf_le (Finset.mem_erase.mpr ⟨e,hb⟩))
  refine le_trans ?_ (K.cost.mono le _)
  let x := L.generic A
  have eq (X : U n) :
      K.h (t.inf L.mark ⊓ L.cyl X x) + K.h ⊤ = K.h (t.inf L.mark) + (n - L.rank X) := by
    rw [← L.full A X t ne, K.modular]; exact congrArg (K.h (t.inf L.mark) + ·) (L.size X _)
  change _ ≤ K.h ((t.inf L.mark ⊓ L.cyl A x) ⊓ L.cyl B x) - K.h (t.inf L.mark ⊓ L.cyl A x)
  rw [inf_assoc, ← L.cylinderMeet]
  linarith only [eq A, eq (L.meet A B)]

variable (Q : Requests I J K)
def model := Q.points L.start

theorem accepts (A : U n) (x : Fin n → Vars J) :
    (L.model Q).read x ∈ (L.model Q).realize (L.raw A) ↔
      (Q.plan L.start).system.forced (L.cyl A x) := by
  rw [Points.mem, ← K.truth]
  exact eventually_congr (Eventually.of_forall fun w => (L.mem A x w).symm)

theorem reflects (A B : U n) :
    (L.model Q).realize (L.raw A) ≤ (L.model Q).realize (L.raw B) ↔
      L.rank A - L.rank (L.meet A B) = 0 := by
  let S := (Q.plan L.start).system
  have lo := (K.cost.nonneg _ _).trans (L.contract A B (L.generic A))
  constructor
  · intro h
    by_contra ne
    have old : S.old 0 (L.cyl B (L.generic A)) := by
      intro d _ i w hw
      apply (L.mem _ _ _).mpr
      rw [show ev w ∘ L.generic A = 0 from other
        (show w ∈ onlyOn (d+1) (Q.code i.val) from hw) (Or.inl (Nat.succ_ne_zero _).symm)]
      exact (L.raw _).zero_mem
    have gen : S.forced (L.cyl A (L.generic A)) :=
      ⟨0,K.cost.holds_base (D := S.init) ⟨{⟨n,A⟩},by simp [mark]⟩⟩
    exact S.separates old (lt_of_le_of_ne lo (Ne.symm ne)) (L.lower A B)
      ((L.accepts Q B _).mp (h ((L.accepts Q A _).mpr gen)))
  · intro hz y hy
    obtain ⟨x,rfl⟩ := (L.model Q).onto y
    apply (L.accepts Q B x).mpr
    apply S.implies ((L.accepts Q A x).mp hy)
    exact le_antisymm ((L.contract A B x).trans hz.le) (K.cost.nonneg _ _)


/-- In particular, the raw rank on named relations factors through equality
of concrete subspaces. -/
theorem uniqueRank (A B : U n)
    (h : (L.model Q).realize (L.raw A) = (L.model Q).realize (L.raw B)) :
    L.rank A = L.rank B := by
  have a := (L.reflects Q A B).mp h.le
  have b := (L.reflects Q B A).mp h.ge
  have c : L.cyl (L.meet A B) (block 0 (L.label ⟨n,A⟩) n) =
      L.cyl (L.meet B A) (block 0 (L.label ⟨n,A⟩) n) := by
    rw [L.cylinderMeet, L.cylinderMeet, inf_comm]
  have e := congrArg K.h c
  rw [L.size,L.size] at e
  linarith

end Language
#print axioms Language.reflects
#print axioms Language.uniqueRank
end
end Graviterra.RankForcing
