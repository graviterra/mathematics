import TetraStereo.Combinatorics.ScopeModel
import TetraStereo.Combinatorics.ScopeGeometry

/-! # The reading belongs to the path, without a preferred support -/
namespace Graviterra.Scope
open Passage RankForcing RankForcing.Table GridMetric LossGrid Radix
noncomputable section
variable {ι : Type} [DecidableEq ι] {S : SignedSelection.Rules} (h : SignedSelection.Output S)
    (c : Clock) (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

variable {A}
def Agree (x y : Name A) : Prop :=
  ∃ s, x.support ⊆ s ∧ y.support ⊆ s ∧ x.level s = y.level s

omit [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] in
theorem agree_on {x y : Name A} {s t : Finset ι} (a : x.support ⊆ s)
    (b : y.support ⊆ s) (e : x.level s = y.level s) (le : s ⊆ t) :
    x.level t = y.level t := by
  rw [x.grow_eq a le,y.grow_eq b le,e]

variable (A)
def agreement : Setoid (Name A) where
  r := Agree
  iseqv := by
    constructor
    · exact fun x => ⟨x.support,Finset.Subset.refl _,Finset.Subset.refl _,rfl⟩
    · rintro x y ⟨s,a,b,e⟩
      exact ⟨s,b,a,e.symm⟩
    rintro x y z ⟨s,a,b,e⟩ ⟨t,r,d,f⟩
    exact ⟨s ∪ t,a.trans Finset.subset_union_left,d.trans Finset.subset_union_right,
      (agree_on a b e Finset.subset_union_left).trans (agree_on r d f Finset.subset_union_right)⟩

abbrev PathSpace := Quotient (agreement A)

def element (x : Name A) : PathSpace A := Quotient.mk _ x

local notation "D" => model h c A
local notation "G" => realized (Charts.globalTable (model h c A))

theorem same_flag {x y : Name A} (e : Agree x y) : (D).flag x = (D).flag y := by
  obtain ⟨s,a,b,p⟩ := e
  apply ((D).identify (x := x) (y := y) (s := s) a b).mpr
  change reading h c (naturalBits c (Box A s)) (x.valid s) = reading h c (naturalBits c (Box A s)) (y.valid s)
  exact (show ∀ {P Q : ℝ → Setoid (Box A s)} (f : CubeAdapt.Path P) (g : CubeAdapt.Path Q),
    P = Q → reading h c (naturalBits c (Box A s)) f =
      reading h c (naturalBits c (Box A s)) g from by
        rintro P _ f g rfl
        rfl) _ _ p

def F : PathSpace A → GridMetric.Flag (termRank (D).globalTable) :=
  Quotient.lift (D).flag fun _ _ e => same_flag h c A e

theorem F_name (x : Name A) : F h c A (element A x) = (D).flag x := rfl

theorem F_gaussian (x y : PathSpace A) :
    ProbabilityTheory.IsGaussian (law (G) (F h c A x) (F h c A y)) :=
  Quotient.inductionOn₂ x y (fun a b => (D).gaussian a b)

theorem F_centered (x : PathSpace A) : average (F h c A x) = 0 :=
  Quotient.inductionOn x (fun a => (D).centered a)

#print axioms agreement
#print axioms same_flag
#print axioms F
#print axioms F_name
#print axioms F_gaussian
#print axioms F_centered
end
end Graviterra.Scope
