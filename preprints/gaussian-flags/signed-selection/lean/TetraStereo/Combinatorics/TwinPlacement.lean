import TetraStereo.Combinatorics.SignedSelection

/-! A two-copy experiment uses the original block and one fresh copy.
The two signed labels may overlap, or may even describe the same partition. -/
namespace Graviterra.SignedSelection
open SignedOrbit BoxTerms RankForcing RankForcing.Table RankClauses MeasureTheory
noncomputable section
variable {R : Rules}

structure Twin (s : Finset ℕ) where
  target : Finset ℕ
  g : Perm
  dis : Disjoint s target
  first : ∀ x y, agrees s x y ↔ agrees target (g.val x) (g.val y)
  second : ∀ x y, outside s x y ↔ outside target (g.val x) (g.val y)
  maps : ∀ l, Supported s l → Supported target (rename g l)

variable {s : Finset ℕ} (T : Twin s)

def Twin.place : Placement where
  count := 1
  block _ := 0
  common _ _ _ _ := rfl
  source _ := s
  separate := by intro i j h; exact (h (Subsingleton.elim _ _)).elim
  copies _ := 2
  positive _ := by decide
  target i := if i.2 = 0 then s else T.target
  send i := if i.2 = 0 then 1 else T.g
  fresh := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    have eq : i = j := Subsingleton.elim _ _
    subst j
    change Fin 2 at k l
    fin_cases k <;> fin_cases l <;> first | exact (h rfl).elim | exact T.dis | exact T.dis.symm
  input := by
    rintro ⟨i,k⟩ x y
    change Fin 2 at k
    fin_cases k
    · exact Iff.rfl
    · exact T.first x y
  rest := by
    rintro ⟨i,k⟩ x y
    change Fin 2 at k
    fin_cases k
    · exact Iff.rfl
    · exact T.second x y

def axis (l : Label) (p : ℚ) : Term Label 1 := .gen (relevel l p)
def pair (x y : Label) : PairData Label := ⟨axis x,axis y⟩

theorem supported_axis {l : Label} (h : Supported s l) (p : ℚ) :
    Supported s (relevel l p) := by
  obtain ⟨i,hi,g,hg,e⟩ := h
  exact ⟨i,hi,g,hg,Label.ext rfl rfl (by have eq := congrArg Label.partition e; exact eq)⟩

theorem marginalAxis (H : Output R) (l : Label) :
    (∀ p q, p ≤ q → R.r (.meet (axis l q) (axis l p)) = R.r (axis l q)) ∧
    (∀ p : ℚ, R.r (axis l p) = std.real (Set.Ici (p:ℝ))) := by
  obtain ⟨i,g,e⟩ := present l
  have a (p : ℚ) : axis l p = cut g i l.sign p :=
    congrArg Term.gen (Label.ext rfl rfl (by have eq := congrArg Label.partition e; exact eq))
  simp_rw [a]
  exact ⟨H.nested g i l.sign,H.marginal g i l.sign⟩

theorem marginalPair (H : Output R) (x y : Label) : Marginals R (pair x y) std std :=
  ⟨(marginalAxis H x).1,(marginalAxis H y).1,(marginalAxis H x).2,(marginalAxis H y).2⟩

theorem sameCopy (H : Output R) (g : Perm) (x y : Label) :
    SamePairs R (pair x y) (pair (rename g x) (rename g y)) := by
  intro p q
  exact (RankAction.rename_rank (R := R) ⟨rename g,H.action g⟩
    (.meet (axis x p) (axis y q))).symm

theorem onBlock {x y : Label} (hx : Supported s x) (hy : Supported s y)
    {a : Term Label 1} (h : Built (pair x y) a) : BlockProgram.onBlock Supported s a := by
  induction h with
  | fst p => exact supported_axis hx p
  | snd q => exact supported_axis hy q
  | meet _ _ ha hb | join _ _ ha hb => exact ⟨ha,hb⟩

theorem Twin.rows (l : Label) (p : ℚ) :
    T.place.plan.rows (relevel l p) = [axis l,axis (rename T.g l)] := by
  rfl

#print axioms Twin.place
#print axioms marginalPair
#print axioms sameCopy
#print axioms onBlock
#print axioms Twin.rows
end
end Graviterra.SignedSelection
