import TetraStereo.Combinatorics.RankMetric
import TetraStereo.Combinatorics.ProductRaw

/-! Give Cauchy codes a new table by taking an ordinary product of their
raw spaces. Inclusion in this product sees every coordinate separately. -/
namespace Graviterra.RankForcing.Table
open RationalPoints Filter Topology
noncomputable section
open Classical
variable {U : ℕ → Type} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : Table U W) {n m : ℕ}

open ProductRaw

def Stable (x : ℕ → U n) := ∀ ε : ℝ, 0 < ε →
  ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, T.d (x i) (x j) < ε
def Seq (n : ℕ) := {x : ℕ → U n // T.Stable x}

def const (a : U n) : T.Seq n :=
  ⟨fun _ => a,fun _ h => ⟨0,fun _ _ _ _ => (T.dSelf a).trans_lt h⟩⟩

def two (f : U n → U n → U n)
    (bound : ∀ a b x y, T.d (f a b) (f x y) ≤ T.d a x + T.d b y)
    (a b : T.Seq n) : T.Seq n := by
  refine ⟨fun i => f (a.val i) (b.val i),?_⟩
  intro ε h
  obtain ⟨k,hk⟩ := a.property _ (half_pos h)
  obtain ⟨l,hl⟩ := b.property _ (half_pos h)
  refine ⟨max k l, fun i hi j hj => (bound _ _ _ _).trans_lt ?_⟩
  have x := hk i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj)
  have y := hl i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj)
  exact (add_lt_add x y).trans_eq (add_halves _)

def one (f : U n → U m) (bound : ∀ a b, T.d (f a) (f b) ≤ T.d a b)
    (a : T.Seq n) : T.Seq m := by
  refine ⟨fun i => f (a.val i),?_⟩
  intro ε h
  obtain ⟨k,hk⟩ := a.property _ h
  exact ⟨k,fun i hi j hj => (bound _ _).trans_lt (hk i hi j hj)⟩

theorem existsRank (a : T.Seq n) : ∃ r, Tendsto (fun i => T.r (a.val i)) atTop (𝓝 r) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := a.property ε hε
  refine ⟨k,fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  exact (T.rBound _ _).trans_lt (hk i hi j hj)

def limR (a : T.Seq n) := (T.existsRank a).choose
theorem limR_spec (a : T.Seq n) :
    Tendsto (fun i => T.r (a.val i)) atTop (𝓝 (T.limR a)) := (T.existsRank a).choose_spec

lemma limConst (a : U n) : T.limR (T.const a) = T.r a :=
  tendsto_nhds_unique (T.limR_spec (T.const a)) tendsto_const_nhds

def seqTable : Table T.Seq (ℕ → W) where
  raw a := pack (fun k => T.raw (a.val k))
  r := T.limR
  all n := T.const (T.all n)
  zero n := T.const (T.zero n)
  join := T.two T.join T.dJoin
  meet := T.two T.meet T.dMeet
  push t := T.one (T.push t) (T.dPush t)
  pull t := T.one (T.pull t) (T.dPull t)
  rawAll := by intro n; simp only [const,T.rawAll,pack_top]
  rawZero := by intro n; simp only [const,T.rawZero,pack_bot]
  rawJoin := by intros; simp only [two,T.rawJoin,pack_sup]
  rawMeet := by intros; simp only [two,T.rawMeet,pack_inf]
  rawPush := by intros; simp only [one,T.rawPush,pack_push]
  rawPull := by intros; simp only [one,T.rawPull,pack_pull]
  norm := by intro n; rw [T.limConst,T.norm]
  mono := by
    intro n a b h
    exact le_of_tendsto_of_tendsto' (T.limR_spec a) (T.limR_spec b)
      fun i => T.mono (ProductRaw.le_iff.mp h i)
  modular := by
    intro n a b
    apply tendsto_nhds_unique_of_eventuallyEq
      ((T.limR_spec (T.two T.meet T.dMeet a b)).add (T.limR_spec (T.two T.join T.dJoin a b)))
      ((T.limR_spec a).add (T.limR_spec b))
    exact Eventually.of_forall fun i => T.modular (a.val i) (b.val i)
  matrix := by
    intro m n t a b
    apply tendsto_nhds_unique_of_eventuallyEq
      ((T.limR_spec (T.two T.join T.dJoin (T.one _ (T.dPush t) a) b)).sub (T.limR_spec b))
      ((T.limR_spec a).sub (T.limR_spec (T.two T.meet T.dMeet a (T.one _ (T.dPull t) b))))
    exact Eventually.of_forall fun i => T.matrix t (a.val i) (b.val i)

lemma limLoss (a b : T.Seq n) :
    Tendsto (fun i => T.loss (a.val i) (b.val i)) atTop (𝓝 (T.seqTable.loss a b)) :=
  (T.limR_spec a).sub (T.limR_spec (T.seqTable.meet a b))

lemma limD (a b : T.Seq n) :
    Tendsto (fun i => T.d (a.val i) (b.val i)) atTop (𝓝 (T.seqTable.d a b)) :=
  (T.limLoss a b).add (T.limLoss b a)

lemma constD (a b : U n) : T.seqTable.d (T.const a) (T.const b) = T.d a b :=
  tendsto_nhds_unique (T.limD (T.const a) (T.const b)) tendsto_const_nhds

def Approaches (x : ℕ → U n) (a : U n) :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, T.d (x i) a < ε

lemma dense (a : T.Seq n) : T.seqTable.Approaches (fun i => T.const (a.val i)) a := by
  intro ε h
  obtain ⟨k,hk⟩ := a.property _ (half_pos h)
  refine ⟨k, fun i hi => lt_of_le_of_lt ?_ (half_lt_self h)⟩
  exact le_of_tendsto (T.limD (T.const (a.val i)) a)
    (eventually_atTop.2 ⟨k,fun j hj => (hk i hi j hj).le⟩)

#print axioms seqTable
#print axioms dense
end
end Graviterra.RankForcing.Table
