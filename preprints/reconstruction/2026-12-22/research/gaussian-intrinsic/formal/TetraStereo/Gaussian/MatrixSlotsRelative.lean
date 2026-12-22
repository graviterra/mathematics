import TetraStereo.Gaussian.MatrixSlotsBivariate
import TetraStereo.Gaussian.MatrixSlotsTrajectory

/-!
# Graviterra — the algebraic orbit theorem modulo an invariant bottom

Every element transcendental over the central ground field and algebraic
over the generator field has zero agreement modulo Q with each invariant
relation functional modulo Q. This includes partial old operators on
finite tuples, without any choice of complements of their subquotients.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Fixed
open Hat ScalarTable ScalarTerms

variable {S : Hat.System} {J E K L : Type} {D : Old (Space S)}
  {C : E → Space S →+ Space S} {q : ℕ → E} {U : ℕ → Space S →+ Space S}
  {Y : Space S → Space S}

theorem Relation.observed [Fintype J] (inc : InAmbient (ambient S) D)
    {Q : Set (J → Space S)} {R : Set (J ⊕ J → Space S)}
    (hq : D.has Q) (hr : D.has R)
    (bot : ∀ x ∈ Q, ∀ y ∈ Q, Sum.elim x y ∈ R)
    (vert : ∀ y, Sum.elim (0 : J → Space S) y ∈ R → y ∈ Q) :
    Relation D Q R := by
  refine ⟨old inc hq,old inc hr,bot,?_⟩
  intro x hx y h
  have hh := (ambient S).diff (inc hr) h (bot x hx 0 ((ambient S).zero (inc hq)))
  apply vert
  have e : Sum.elim x y - Sum.elim x (0 : J → Space S) = Sum.elim (0 : J → Space S) y := by
    funext a
    cases a <;> simp
  exact e ▸ hh

def operator (Y : Space S → Space S) : Set (Unit ⊕ Unit → Space S) :=
  {v | Y (v (.inl ())) = v (.inr ())}

lemma of_graph (h : Guard D (ScalarTerms.graph Y)) :
    Relation D {0} (operator Y) := by
  have hz : Y 0 = 0 := (ambient S).zero h.arithmetic
  refine ⟨⟨bot_has (ambient S).alg,?_⟩,
    h.pull (fun b => if b then Sum.inr () else Sum.inl ()),?_,?_⟩
  · rintro Z _ _ _ rfl
    exact funext fun _ => Z.map_zero
  · rintro _ rfl _ rfl
    exact hz
  rintro _ rfl y hy
  have z : Y 0 = y () := hy
  exact funext fun j => by cases j; exact z.symm.trans hz

lemma old_or_center (inc : InAmbient (ambient S) D)
    (h : D.has (ScalarTerms.graph Y) ∨ Central (ambient S) Y) :
    Guard D (ScalarTerms.graph Y) := by
  rcases h with h|h
  · exact old inc h
  exact ⟨h.1,fun Z hz _ v hv => (h.2 Z hz (v false)).trans (congrArg Z hv)⟩

variable [Field K] [Field L] [Algebra K L] [Algebra (RatFunc K) L]
  [IsScalarTower K (RatFunc K) L]
  {g : L →+* AddMonoid.End (Space S)}
  (M : Setup (ambient S) D C q U) (A : Acts D g)
  (gen : g (algebraMap (RatFunc K) L RatFunc.X) = U 0)
  (hc : ∀ a, Central (ambient S) (g (algebraMap K L a)))
  {x : L} (tr : Transcendental K x) (alg : IsIntegral (RatFunc K) x)

include M A gen hc tr alg

theorem relative [Fintype J] {Q : Set (J → Space S)} {R : Set (J ⊕ J → Space S)}
    (r : Relation D Q R) : solution R (g x) = Q := by
  obtain ⟨d,k,c,e,ne⟩ := Bivariate.relation x tr alg
  exact separate (c := fun i j => algebraMap K L (c i j))
    M A r gen (fun i j => hc _) e ne

theorem gap (h : Guard D (ScalarTerms.graph Y)) : Gap (ranked S) Y (g x) := by
  have e := relative M A gen hc tr alg (of_graph h)
  apply full_gap M.ranks h.arithmetic (A.has x)
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr ((ambient S).zero
      ((ambient S).alg.cap h.arithmetic (A.has x))))
  rintro v ⟨hv,hw⟩
  have s : (fun _ : Unit => v false) ∈ solution (operator Y) (g x) :=
    (show Y (v false) = v true from hv).trans (Eq.symm hw)
  rw [e] at s
  have z : v false = 0 := congrFun s ()
  have y : v true = 0 :=
    (show v true = g x (v false) from Eq.symm hw).trans
      ((congrArg (g x) z).trans (g x).map_zero)
  exact funext fun b => by cases b with | false => exact z | true => exact y

#print axioms Relation.observed
#print axioms of_graph
#print axioms old_or_center
#print axioms relative
#print axioms gap

end Graviterra.MatrixSlots.Fixed
