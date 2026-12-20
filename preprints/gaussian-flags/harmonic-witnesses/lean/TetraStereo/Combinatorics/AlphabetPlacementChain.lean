import TetraStereo.Combinatorics.AlphabetPlacementIncidence
import TetraStereo.Combinatorics.AlphabetPlacementProfiles

/-!
# Signed quantile sums on a single chain

The signed constant and the positive levels generate the cone. We
require only the pair formula on this cone. The reading of every sum
and every dilation is then forced by metric uniqueness. Zero entropy
increments, repeated levels and signed starting times are included.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet GridMetric Replication Real Filter
open scoped Topology
noncomputable section

/-- Real-valued initial loss, followed by nonnegative increments.
A single level represents the positive unit interval at that level. -/
inductive Expression
  | initial (a : ℝ)
  | unit (t : ℝ)
  | add (x y : Expression)
  | times (a : ℝ) (ha : 0 ≤ a) (x : Expression)

namespace Expression
variable {K : Option ℝ → Option ℝ → ℝ}

def eval (f : Option ℝ → ℝ) : Expression → ℝ
  | initial a => a * f none
  | unit t => f (some t)
  | add x y => eval f x + eval f y
  | times a _ x => a * eval f x

def gram (K : Option ℝ → Option ℝ → ℝ) (x y : Expression) :=
  x.eval (fun i => y.eval (K i))

theorem evalAdd (f g : Option ℝ → ℝ) (x : Expression) :
    x.eval (fun i => f i + g i) = x.eval f + x.eval g := by
  induction x <;> simp_all only [eval] <;> ring

theorem evalMul (c : ℝ) (f : Option ℝ → ℝ) (x : Expression) :
    x.eval (fun i => c * f i) = c * x.eval f := by
  induction x <;> simp_all only [eval] <;> ring

@[simp] theorem gramAddLeft (x y z : Expression) :
    gram K (add x y) z = gram K x z + gram K y z := rfl

@[simp] theorem gramMulLeft (a : ℝ) (ha : 0 ≤ a) (x y : Expression) :
    gram K (times a ha x) y = a * gram K x y := rfl

@[simp] theorem gramAddRight (x y z : Expression) :
    gram K x (add y z) = gram K x y + gram K x z :=
  evalAdd (fun i => y.eval (K i)) (fun i => z.eval (K i)) x

@[simp] theorem gramMulRight (a : ℝ) (ha : 0 ≤ a) (x y : Expression) :
    gram K x (times a ha y) = a * gram K x y :=
  evalMul a (fun i => y.eval (K i)) x

def normed (n : ℕ) (x : Expression) := times (1 / √(n:ℝ)) (by positivity) x

theorem gramNorm (x y : Expression) (n : ℕ) :
    gram K (x.normed n) (y.normed n) = gram K x y / n := by
  rw [normed,normed,gramMulLeft,gramMulRight,← mul_assoc,← _root_.sq,div_pow,one_pow,
    sq_sqrt (Nat.cast_nonneg n)]
  ring

def word (a : ℝ) (w : ℝ → ℝ) (hw : ∀ i, 0 ≤ w i) :=
  assemble add (initial a) (fun t => times (w t) (hw t) (unit t))

end Expression

variable {L : Type} [CompleteLattice L] {R : Rank L} (G : Geometry R)
  (K : Option ℝ → Option ℝ → ℝ)

/-- The restriction of the pair law to a single chain. The table K
records the overlap of any two positive layers and of the full layer. -/
structure ChainReading where
  read : Expression → Flag R
  pairing : ∀ x y, cross G (read x) (read y) = Expression.gram K x y

namespace ChainReading
open Expression
variable {G K} (u : ChainReading G K)

theorem energy (x : Expression) :
    sq G (u.read x) (origin G) = gram K x x := by
  have z := sq_expansion G (u.read x) (u.read x)
  rw [sq_same,u.pairing] at z
  linarith

theorem distance (x y : Expression) :
    sq G (u.read x) (u.read y) = gram K x x + gram K y y - 2 * gram K x y := by
  rw [sq_expansion,u.energy,u.energy,u.pairing]

include u in
theorem comm (x y : Expression) : gram K x y = gram K y x := by
  have h := sq_symm G (u.read x) (u.read y)
  rw [u.distance,u.distance] at h
  linarith

theorem scaleRead (a : ℝ) (ha : 0 ≤ a) (x : Expression) :
    u.read (times a ha x) = scale G a (u.read x) := by
  symm
  apply (sq_sep G _ _).mp
  rw [radial G _ _ _ ha,u.distance,u.energy,u.energy]
  simp only [gramMulLeft,gramMulRight]
  ring

theorem addRead (x y : Expression) :
    u.read (add x y) = plus G (u.read x) (u.read y) := by
  let m := times (1/2) (by norm_num) (add x y)
  have h : u.read m = half G (u.read x) (u.read y) := by
    apply GridMetric.unique
    · rw [u.distance,u.distance]
      simp only [m,gramMulLeft,gramMulRight,gramAddLeft,gramAddRight,u.comm y x]
      exact le_of_eq (by ring)
    · rw [u.distance,u.distance]
      simp only [m,gramMulLeft,gramMulRight,gramAddLeft,gramAddRight,u.comm y x]
      exact le_of_eq (by ring)
  rw [← twice_half,← h,← u.scaleRead 2 (by norm_num)]
  apply (sq_sep G _ _).mp
  rw [u.distance]
  simp only [m,gramMulLeft,gramMulRight]
  ring

theorem assembledRead (n : ℕ) (a : ℝ) (w : ℝ → ℝ) (hw : ∀ i, 0 ≤ w i) (ts : List ℝ) :
    u.read ((word a w hw ts).normed n) =
    assemble (plus G) (scale G (1 / √(n:ℝ)) (u.read (.initial a)))
      (scaled (scale G) w n (fun t => u.read (.unit t))) ts := by
  induction ts with
  | nil => exact u.scaleRead _ _ _
  | cons t ts ih =>
    let r := word a w hw ts
    let q := times (w t / √(n:ℝ)) (div_nonneg (hw t) (sqrt_nonneg _)) (.unit t)
    have step : u.read ((add (times (w t) (hw t) (.unit t)) r).normed n) =
        u.read (add q (r.normed n)) := by
      apply (sq_sep G _ _).mp
      rw [u.distance]
      simp only [q,normed,gramMulLeft,gramMulRight,gramAddLeft,gramAddRight]
      ring
    change u.read ((add _ r).normed n) = plus G _ _
    rw [step,u.addRead,u.scaleRead]
    exact congrArg (plus G _) ih

end ChainReading
#print axioms Expression.gramNorm
#print axioms ChainReading.energy
#print axioms ChainReading.scaleRead
#print axioms ChainReading.addRead
#print axioms ChainReading.assembledRead
end
end Graviterra.AlphabetPlacement
