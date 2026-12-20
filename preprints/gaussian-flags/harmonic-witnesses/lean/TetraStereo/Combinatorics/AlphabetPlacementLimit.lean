import TetraStereo.Combinatorics.AlphabetPlacementReading

/-!
# Limiting covariances for signed chains on placed codes

Apply the ordinary entropy convergence at every pair of levels occurring
in two finite expressions. Both sides of every copy comparison have
this same limiting covariance. This includes all variances.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet GridMetric Replication Real Filter SignedOrbit SignedSelection Expression
open scoped Topology
noncomputable section
namespace Expression

theorem evalLimit (F : ℕ → Option ℝ → ℝ) (f : Option ℝ → ℝ)
    (h : ∀ i, Tendsto (fun n => F n i / n) atTop (𝓝 (f i))) (x : Expression) :
    Tendsto (fun n => x.eval (F n) / n) atTop (𝓝 (x.eval f)) := by
  induction x with
  | initial a => simpa only [eval,mul_div_assoc] using (h none).const_mul a
  | unit t => exact h (some t)
  | add x y u v => simpa only [eval,add_div] using u.add v
  | times a _ x u => simpa only [eval,mul_div_assoc] using u.const_mul a

theorem gramLimit (K : ℕ → Option ℝ → Option ℝ → ℝ) (k : Option ℝ → Option ℝ → ℝ)
    (h : ∀ i j, Tendsto (fun n => K n i j / n) atTop (𝓝 (k i j))) (x y : Expression) :
    Tendsto (fun n => gram (K n) (x.normed n) (y.normed n)) atTop (𝓝 (gram k x y)) := by
  simp only [gramNorm]
  exact evalLimit (fun n i => y.eval (K n i)) (fun i => y.eval (k i))
    (fun i => evalLimit (fun n => K n i) (k i) (h i) y) x

end Expression

namespace Diagram
variable {d : ℕ} {q : Fin d → ℕ} (D : Diagram q)
  {f : ∀ n, ∀ j : Index q, D.source n j.1 ≃ D.target n j}
  (P : ∀ n, Layout q (D.source n) (D.target n) (f n))
  (j : Index q) {X : Type} {v : ℝ → (D.toFormat j).space → X} {first : ℝ}

theorem before (h : LossPath v first) (n : ℕ) :
    LossPath (D.original (P n) j v first) (min first 0) :=
  ((D.fromFormat j).codedPath n (D.width n j.1) (h.pull (D.move j.1 j.2))).pull ((P n).left j.1)

theorem after (h : LossPath v first) (n : ℕ) :
    LossPath (D.moved (P n) j v first) (min first 0) :=
  ((D.toFormat j).codedPath n (D.width n j.1) h).pull (D.transported (P n) j)

theorem gramBoth (h : LossPath v first) (x y : Expression) :
    Tendsto (fun n => gram (overlap (D.original (P n) j v first) (min first 0))
      (x.normed n) (y.normed n)) atTop (𝓝 (gram (overlap v (min first 0)) x y)) ∧
    Tendsto (fun n => gram (overlap (D.moved (P n) j v first) (min first 0))
      (x.normed n) (y.normed n)) atTop (𝓝 (gram (overlap v (min first 0)) x y)) := by
  constructor
  · apply gramLimit
    intro a b
    unfold overlap
    simp_rw [div_right_comm _ (Real.log 2) (_ : ℕ)]
    exact (D.placedLimit P j h _).1.div_const _
  · apply gramLimit
    intro a b
    unfold overlap
    simp_rw [div_right_comm _ (Real.log 2) (_ : ℕ)]
    exact (D.placedLimit P j h _).2.div_const _

variable {L : Type} [CompleteLattice L] {R : Rank L} {G : Geometry R}
  (M : ∀ n, Readings G (Cube ((P n).src j.1)))

def leftFlag (h : LossPath v first) (x : Expression) (n : ℕ) :=
  ((M n).chart (D.before P j h n)).read (x.normed n)

def rightFlag (h : LossPath v first) (x : Expression) (n : ℕ) :=
  ((M n).chart (D.after P j h n)).read (x.normed n)

theorem pairLimit (h : LossPath v first) (x y : Expression) :
    Tendsto (fun n => cross G (D.leftFlag P j M h x n) (D.leftFlag P j M h y n))
      atTop (𝓝 (gram (overlap v (min first 0)) x y)) ∧
    Tendsto (fun n => cross G (D.rightFlag P j M h x n) (D.rightFlag P j M h y n))
      atTop (𝓝 (gram (overlap v (min first 0)) x y)) := by
  simp only [leftFlag,rightFlag,ChainReading.pairing]
  exact D.gramBoth P j h x y

theorem energyLimit (h : LossPath v first) (x : Expression) :
    Tendsto (fun n => sq G (D.leftFlag P j M h x n) (origin G))
      atTop (𝓝 (gram (overlap v (min first 0)) x x)) ∧
    Tendsto (fun n => sq G (D.rightFlag P j M h x n) (origin G))
      atTop (𝓝 (gram (overlap v (min first 0)) x x)) := by
  simp only [leftFlag,rightFlag,ChainReading.energy]
  exact D.gramBoth P j h x x

end Diagram

#print axioms Expression.gramLimit
#print axioms Diagram.gramBoth
#print axioms Diagram.pairLimit
#print axioms Diagram.energyLimit
end
end Graviterra.AlphabetPlacement
