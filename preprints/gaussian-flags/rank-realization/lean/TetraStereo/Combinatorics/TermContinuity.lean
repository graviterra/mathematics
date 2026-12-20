import TetraStereo.Combinatorics.RankGeometry
import TetraStereo.Combinatorics.RankBoxes

/-! Every occurrence contributes at most its generator discrepancy.
The bound works for repeated symbols, all arities and varying tables. -/
namespace Graviterra.RankForcing.Table
open RationalPoints Filter Topology
noncomputable section
open Classical
variable {U : ℕ → Type} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : Table U W) {n m : ℕ}

variable {Λ : Type}

def run (f : Λ → U 1) : ∀ {n}, Term Λ n → U n
  | _, .zero k => T.zero k
  | _, .all k => T.all k
  | _, .gen l => f l
  | _, .meet a b => T.meet (run f a) (run f b)
  | _, .join a b => T.join (run f a) (run f b)
  | _, .push t a => T.push t (run f a)
  | _, .pull t a => T.pull t (run f a)

def cost (e : Λ → ℝ) : ∀ {n}, Term Λ n → ℝ
  | _, .zero _ => 0
  | _, .all _ => 0
  | _, .gen l => e l
  | _, .meet a b => cost e a + cost e b
  | _, .join a b => cost e a + cost e b
  | _, .push _ a => cost e a
  | _, .pull _ a => cost e a

theorem budget (f g : Λ → U 1) (e : Λ → ℝ) (le : ∀ l, T.d (f l) (g l) ≤ e l)
    (a : Term Λ n) : T.d (T.run f a) (T.run g a) ≤ cost e a := by
  induction a with
  | zero | all => simp [run,cost,T.dSelf]
  | gen l => exact le l
  | meet a b h k => exact (T.dMeet _ _ _ _).trans (add_le_add h k)
  | join a b h k => exact (T.dJoin _ _ _ _).trans (add_le_add h k)
  | push t a h => exact (T.dPush t _ _).trans h
  | pull t a h => exact (T.dPull t _ _).trans h

theorem cost_limit (e : ℕ → Λ → ℝ) (h : ∀ l, Tendsto (fun i => e i l) atTop (𝓝 0))
    (a : Term Λ n) : Tendsto (fun i => cost (e i) a) atTop (𝓝 0) := by
  induction a with
  | zero | all => exact tendsto_const_nhds
  | gen l => exact h l
  | meet a b u v | join a b u v => simpa only [cost,add_zero] using u.add v
  | push t a u | pull t a u => exact u

theorem transport (F : ℕ → Table U W) (x y : ℕ → Λ → U 1)
    (h : ∀ l, Tendsto (fun i => (F i).d (x i l) (y i l)) atTop (𝓝 0))
    (a : Term Λ n) :
    Tendsto (fun i => (F i).r ((F i).run (x i) a) - (F i).r ((F i).run (y i) a))
      atTop (𝓝 0) := by
  let e := fun i l => (F i).d (x i l) (y i l)
  have lim := cost_limit e h a
  have neg : Tendsto (fun i => -cost (e i) a) atTop (𝓝 0) := by simpa only [neg_zero] using lim.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le neg lim ?_ ?_
  · intro i
    exact (abs_le.mp (((F i).rBound _ _).trans
      ((F i).budget (x i) (y i) (e i) (fun _ => le_rfl) a))).1
  · intro i
    exact (abs_le.mp (((F i).rBound _ _).trans
      ((F i).budget (x i) (y i) (e i) (fun _ => le_rfl) a))).2

def distance (a b : T.family n) :=
  T.size a - T.size (a ⊓ b) + (T.size b - T.size (b ⊓ a))

lemma byCodes (x y : U n) : T.distance (T.realize x) (T.realize y) = T.d x y := by
  have h (a b : U n) : T.realize a ⊓ T.realize b = T.realize (T.meet a b) :=
    Subtype.ext (T.representation.inf a b).symm
  simp only [distance,h,T.realize_size]
  rfl

theorem generated (R : Term.Rules Λ Term.Valid) (a : (Term.universal R).seqTable.family n) :
    ∃ x : ℕ → Term Λ n, Tendsto (fun i =>
      (Term.universal R).seqTable.distance (interpret R (x i)) a) atTop (𝓝 0) := by
  let S := Term.universal R
  let c := S.seqTable.code a
  refine ⟨c.val,?_⟩
  have eq : S.seqTable.realize c = a := S.seqTable.realize_code _
  change Tendsto (fun i => S.seqTable.distance (S.seqTable.realize (S.const (c.val i))) a)
    atTop (𝓝 0)
  rw [← eq]
  simp only [S.seqTable.byCodes]
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨k,hk⟩ := S.dense c ε he
  exact ⟨k,fun i hi => by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (S.seqTable.dLo _ _)]
    exact hk i hi⟩

#print axioms budget
#print axioms transport
#print axioms generated
end
end Graviterra.RankForcing.Table
