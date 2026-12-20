import TetraStereo.Combinatorics.StrictRanks
import Mathlib.Topology.Instances.Real.Lemmas

/-! Uniform continuity of the rational operations for rank distance. -/
namespace Graviterra.RankForcing.Table
open RationalPoints Filter Topology
noncomputable section
open Classical
variable {U : ℕ → Type} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : Table U W) {n m : ℕ}

def loss (a b : U n) := T.r a - T.r (T.meet a b)
def d (a b : U n) := T.loss a b + T.loss b a

lemma lossJoin (a b : U n) : T.loss a b = T.r (T.join a b) - T.r b := by
  unfold loss
  linarith only [T.modular a b]
lemma lossLo (a b : U n) : 0 ≤ T.loss a b :=
  sub_nonneg.mpr (T.mono (by rw [T.rawMeet]; exact inf_le_left))
lemma lossLe (a b : U n) : T.r a - T.r b ≤ T.loss a b :=
  sub_le_sub_left (T.mono (by rw [T.rawMeet]; exact inf_le_right)) _
lemma zeroOfLe {a b : U n} (h : T.raw a ≤ T.raw b) : T.loss a b = 0 :=
  sub_eq_zero.mpr (T.congr (by rw [T.rawMeet,inf_eq_left.mpr h]))

lemma decrease {a b c d : U n} (h : T.raw a ≤ T.raw c) (g : T.raw d ≤ T.raw b) :
    T.loss a b ≤ T.loss c d := by
  calc
    _ ≤ T.loss c b := by
      rw [T.lossJoin,T.lossJoin]
      exact sub_le_sub (T.mono (by rw [T.rawJoin,T.rawJoin]; exact sup_le_sup h le_rfl)) le_rfl
    _ ≤ _ := sub_le_sub_left (T.mono (by rw [T.rawMeet,T.rawMeet]; exact inf_le_inf le_rfl g)) _

lemma lossTri (a b c : U n) : T.loss a c ≤ T.loss a b + T.loss b c := by
  have h := T.decrease (a := T.meet a b) (b := c) (c := b) (d := c)
    (by rw [T.rawMeet]; exact inf_le_right) le_rfl
  have k : T.r (T.meet (T.meet a b) c) ≤ T.r (T.meet a c) :=
    T.mono (by simp only [T.rawMeet]; exact inf_le_inf inf_le_left le_rfl)
  unfold loss at *
  linarith only [h,k]

lemma dLo (a b : U n) : 0 ≤ T.d a b := add_nonneg (T.lossLo _ _) (T.lossLo _ _)
lemma dSym (a b : U n) : T.d a b = T.d b a := add_comm _ _
lemma dSelf (a : U n) : T.d a a = 0 := by
  simp only [d,T.zeroOfLe (a := a) le_rfl,add_zero]
lemma dTri (a b c : U n) : T.d a c ≤ T.d a b + T.d b c := by
  unfold d
  linarith only [T.lossTri a b c,T.lossTri c b a]
lemma rBound (a b : U n) : |T.r a - T.r b| ≤ T.d a b := by
  unfold d
  apply abs_le.mpr
  constructor <;> linarith only [T.lossLo a b,T.lossLo b a,T.lossLe a b,T.lossLe b a]

lemma meetLoss (a b x y : U n) :
    T.loss (T.meet a b) (T.meet x y) ≤ T.loss a x + T.loss b y := by
  let p := T.meet a b
  have h := T.decrease (a := p) (b := x) (c := a) (d := x)
    (by dsimp [p]; rw [T.rawMeet]; exact inf_le_left) le_rfl
  have k := T.decrease (a := T.meet p x) (b := y) (c := b) (d := y)
    (by dsimp [p]; rw [T.rawMeet,T.rawMeet]; exact inf_le_left.trans inf_le_right) le_rfl
  have e : T.r (T.meet p (T.meet x y)) = T.r (T.meet (T.meet p x) y) :=
    T.congr (by simp only [T.rawMeet,inf_assoc])
  change T.loss p _ ≤ _
  unfold loss at *
  linarith only [h,k,e]

lemma dMeet (a b x y : U n) :
    T.d (T.meet a b) (T.meet x y) ≤ T.d a x + T.d b y := by
  unfold d
  linarith only [T.meetLoss a b x y,T.meetLoss x y a b]

lemma joinLoss (a b x y : U n) :
    T.loss (T.join a b) (T.join x y) ≤ T.loss a x + T.loss b y := by
  let p := T.join x y
  have h := T.decrease (a := a) (b := p) (c := a) (d := x) le_rfl
    (by dsimp [p]; rw [T.rawJoin]; exact le_sup_left)
  have k := T.decrease (a := b) (b := T.join a p) (c := b) (d := y) le_rfl
    (by dsimp [p]; rw [T.rawJoin,T.rawJoin]; exact le_sup_right.trans le_sup_right)
  have e : T.r (T.join (T.join a b) p) = T.r (T.join b (T.join a p)) :=
    T.congr (by simp only [T.rawJoin]; ac_rfl)
  change T.loss _ p ≤ _
  simp only [T.lossJoin] at *
  linarith only [h,k,e]
lemma dJoin (a b x y : U n) :
    T.d (T.join a b) (T.join x y) ≤ T.d a x + T.d b y := by
  unfold d
  linarith only [T.joinLoss a b x y,T.joinLoss x y a b]

lemma pushLoss (t : Fin m → Fin n → ℚ) (a b : U n) :
    T.loss (T.push t a) (T.push t b) ≤ T.loss a b := by
  rw [T.lossJoin,T.matrix]
  exact T.decrease (a := a) (b := T.pull t (T.push t b)) le_rfl
    (by rw [T.rawPull,T.rawPush]; exact Submodule.le_comap_map _ _)
lemma dPush (t : Fin m → Fin n → ℚ) (a b : U n) :
    T.d (T.push t a) (T.push t b) ≤ T.d a b :=
  add_le_add (T.pushLoss _ _ _) (T.pushLoss _ _ _)

lemma pullLoss (t : Fin m → Fin n → ℚ) (a b : U m) :
    T.loss (T.pull t a) (T.pull t b) ≤ T.loss a b := by
  have e : T.r (T.meet (T.pull t a) (T.pull t b)) = T.r (T.pull t (T.meet a b)) :=
    T.congr (by simp only [T.rawMeet,T.rawPull]; rfl)
  unfold loss
  rw [e]
  exact T.contract _ _ _
lemma dPull (t : Fin m → Fin n → ℚ) (a b : U m) :
    T.d (T.pull t a) (T.pull t b) ≤ T.d a b :=
  add_le_add (T.pullLoss _ _ _) (T.pullLoss _ _ _)

#print axioms lossTri
#print axioms dPush
#print axioms dMeet
end
end Graviterra.RankForcing.Table
