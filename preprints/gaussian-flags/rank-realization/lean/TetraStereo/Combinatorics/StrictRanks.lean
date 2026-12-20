import TetraStereo.Combinatorics.FiniteRanks
import Mathlib.Data.List.OfFn

/-! No countability assumption on the family of subspaces is needed.
Codes are finite trees whose nodes store the input rational forms. -/
namespace Graviterra.RankForcing
open RationalPoints
noncomputable section
open Classical
variable {U : ℕ → Type} {J : Type} {W X : Type*}
    [AddCommGroup W] [Module ℚ W] [AddCommGroup X] [Module ℚ X]
    {m n : ℕ}

inductive Slot (U : ℕ → Type) where
  | initial (a : Σ n, U n)
  | request (i : Operators.Kinds U) (inputs : List (List ((ℕ × Slot U × ℕ) × ℚ)))

def writeForm (v : Vars J) : List (Key J × ℚ) :=
  v.support.toList.map fun p => (p,v p)

lemma writeForm_inj : Function.Injective (writeForm (J := J)) := by
  have read (x y : Vars J) (e : writeForm x = writeForm y) (p : Key J) (h : x p ≠ 0) :
      x p = y p := by
    have mem : (p,x p) ∈ writeForm y := by
      rw [← e]
      exact List.mem_map.mpr ⟨p,by simpa using h,rfl⟩
    obtain ⟨k,_,he⟩ := List.mem_map.mp mem
    obtain ⟨rfl,h'⟩ := Prod.mk.inj he
    exact h'.symm
  intro x y e
  ext p
  by_cases hx : x p = 0
  · by_cases hy : y p = 0
    · rw [hx,hy]
    exact (read _ _ e.symm p hy).symm
  exact read _ _ e p hx

namespace Table
variable (T : Table U W)

def ids : (Σ n, U n) ↪ Slot U := ⟨.initial,fun _ _ h => Slot.initial.inj h⟩

def codes : (T.operations ids).Codes where
  toFun x := .request x.1 (List.ofFn (writeForm ∘ x.2))
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    obtain ⟨rfl,h⟩ := Slot.request.inj eq
    exact congrArg (Sigma.mk i) <| funext fun k =>
      writeForm_inj (congrFun (List.ofFn_injective h) k)

def rational := (T.operations ids).points T.codes
abbrev Space := T.rational.Space

/-- The raw insertion may identify different codes. In the new space
inclusion is equivalent to zero directed rank defect. -/
structure Representation (X : Type*) [AddCommGroup X] [Module ℚ X] where
  rel : ∀ {n}, U n → Rel X n
  inc : ∀ {n} (a b : U n), rel a ≤ rel b ↔ T.r a - T.r (T.meet a b) = 0
  rankEq : ∀ {n} (a b : U n), rel a = rel b → T.r a = T.r b
  top : ∀ n, rel (T.all n) = ⊤
  bot : ∀ n, rel (T.zero n) = ⊥
  sup : ∀ {n} (a b : U n), rel (T.join a b) = rel a ⊔ rel b
  inf : ∀ {n} (a b : U n), rel (T.meet a b) = rel a ⊓ rel b
  map : ∀ {m n} (t : Fin m → Fin n → ℚ) a,
    rel (T.push t a) = (rel a).map (mat X t)
  comap : ∀ {m n} (t : Fin m → Fin n → ℚ) a,
    rel (T.pull t a) = (rel a).comap (mat X t)

def representation : T.Representation T.Space where
  rel a := T.rational.realize (T.raw a)
  inc a b := (T.operations ids).inclusion T.codes a b
  rankEq a b := (T.language ids).uniqueRank ((T.operations ids).requests T.codes) a b
  top n := by rw [T.rawAll,T.rational.top]
  bot n := by rw [T.rawZero,T.rational.bot]
  sup a b := (T.operations ids).sums T.codes a b
  inf a b := by rw [T.rawMeet,T.rational.inf]
  map t a := (T.operations ids).images T.codes a t
  comap t a := by rw [T.rawPull,T.rational.comap]

end Table
#print axioms Table.codes
#print axioms Table.representation
end
end Graviterra.RankForcing
