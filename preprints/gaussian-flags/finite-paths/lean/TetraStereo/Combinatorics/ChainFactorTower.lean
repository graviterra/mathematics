import TetraStereo.Combinatorics.ChainFactorDigit

/-! # Product coordinates for a strict tower of uniform partitions

Level zero distinguishes nothing. The final level distinguishes every
pair. Any repeated input levels will be removed before forming this tower.
-/
namespace Graviterra.ChainFactor
open CubeAdapt
noncomputable section
variable {α : Type} {m : ℕ}

structure Tower (α : Type) (m : ℕ) where
  level : Fin (m+1) → Setoid α
  order : StrictAnti level
  uniform : ∀ j, Uniform (level j)
  first : level 0 = ⊤
  last : level (Fin.last m) = ⊥

def Same {D : Fin m → Type} (j : Fin (m+1)) (x y : ∀ i, D i) :=
  ∀ i, i.val < j.val → x i = y i

lemma same_step {D : Fin m → Type} (j : Fin m) (x y : ∀ i, D i) :
    Same j.succ x y ↔ Same j.castSucc x y ∧ x j = y j := by
  constructor
  · intro w
    exact ⟨fun i hi => w i (Nat.lt_succ_of_lt hi),w j (Nat.lt_succ_self _)⟩
  rintro ⟨w,h⟩ i hi
  by_cases e : i = j
  · exact e.symm ▸ h
  exact w i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun h => e (Fin.ext h)))

lemma same_last {D : Fin m → Type} (x y : ∀ i, D i) :
    Same (Fin.last m) x y ↔ x = y :=
  ⟨fun w => funext (fun i => w i i.isLt),fun h i _ => congrFun h i⟩

namespace Tower
variable (T : Tower α m) (a : α)

def width (i : Fin m) := radix (T.level i.succ) (T.level i.castSucc) a

def D (i : Fin m) := Fin (T.width a i)

theorem separates (i : Fin m) : ∃ x y, (T.level i.castSucc).r x y ∧
    ¬ (T.level i.succ).r x y := by
  by_contra! w
  exact (T.order (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).not_ge (fun x y => w x y)

variable [Finite α]

def atDigit (i : Fin m) : Digit (T.level i.succ) (T.level i.castSucc) (T.width a i) :=
  digit (T.order (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le (T.uniform _) (T.uniform _) a

theorem width_gt_one (i : Fin m) : 1 < T.width a i := by
  obtain ⟨x,y,v,w⟩ := T.separates i
  have z : (T.atDigit a i).read x ≠ (T.atDigit a i).read y :=
    fun h => w (((T.atDigit a i).step x y).mpr ⟨v,h⟩)
  omega

def words (x : α) (i : Fin m) : T.D a i := (T.atDigit a i).read x

theorem prefixes (j : Fin (m+1)) (x y : α) :
    (T.level j).r x y ↔ Same j (T.words a x) (T.words a y) := by
  induction j using Fin.induction with
  | zero =>
    rw [T.first]
    exact ⟨fun _ i h => (Nat.not_lt_zero _ h).elim,fun _ => trivial⟩
  | succ j ih => rw [same_step,(T.atDigit a j).step,ih];rfl

theorem onto_prefixes (w : ∀ i, T.D a i) (j : Fin (m+1)) :
    ∃ x, Same j (T.words a x) w := by
  induction j using Fin.induction with
  | zero => exact ⟨a,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ j ih =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨y,s,r⟩ := (T.atDigit a j).free x (w j)
    exact ⟨y,(same_step j _ _).mpr ⟨fun i hi =>
      (((T.prefixes a _ x y).mp s) i hi).symm.trans (h i hi),r⟩⟩

def encode : α ≃ (∀ i, T.D a i) :=
  Equiv.ofBijective (T.words a) ⟨by
    intro x y e
    have f := (T.prefixes a (Fin.last m) x y).mpr ((same_last _ _).mpr e)
    rw [T.last] at f
    exact f,by
    intro w
    obtain ⟨x,f⟩ := T.onto_prefixes a w (Fin.last m)
    exact ⟨x,(same_last _ _).mp f⟩⟩

theorem adapted (j : Fin (m+1)) (x y : α) :
    (T.level j).r x y ↔ Same j (T.encode a x) (T.encode a y) := T.prefixes a j x y

#print axioms width_gt_one
#print axioms onto_prefixes
#print axioms encode
#print axioms adapted
end Tower
end
end Graviterra.ChainFactor
