import TetraStereo.Combinatorics.SeedWire
import TetraStereo.Combinatorics.SeedAntipode

/-! Syntax for finite positive combinations on independent blocks.
The ambient function space is only bookkeeping. Every geometric law
for a combination uses the independence certificate On. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection Harmonic MeasureTheory
noncomputable section

abbrev Code := Label → ℝ
def point (l : Label) : Code := by
  classical
  exact fun k => if k = relevel l 0 then 1 else 0

def actCode (g : Perm) : Code →ₗ[ℝ] Code where
  toFun a l := a ((rename g).symm l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

inductive On : Finset ℕ → Code → Prop
  | zero (s) : On s 0
  | basic {s l} : Supported s l → On s (point l)
  | scale {s a} {c : ℝ} : 0 ≤ c → On s a → On s (c • a)
  | add {s t a b} : Disjoint s t → On s a → On t b → On (s ∪ t) (a+b)
  | relabel {s a} {g : Perm} : Within s g.val → On s a → On s (actCode g a)
  | mono {s t a} : s ⊆ t → On s a → On t a

variable {ι : Type} {S : ι → Finset ℕ} {f : ι → Code}

lemma apartSum (d : Pairwise fun i j => Disjoint (S i) (S j))
    {j : ι} {u : Finset ι} (h : j ∉ u) : Disjoint (S j) (u.biUnion S) := by
  refine Finset.disjoint_left.mpr fun x hx hb => ?_
  obtain ⟨k,hk,v⟩ := Finset.mem_biUnion.mp hb
  exact Finset.disjoint_left.mp (d (show j ≠ k by rintro rfl; contradiction)) hx v

lemma onSum (d : Pairwise fun i j => Disjoint (S i) (S j))
    (h : ∀ i, On (S i) (f i)) (u : Finset ι) :
    On (u.biUnion S) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi,Finset.biUnion_insert]
    exact .add (apartSum d hi) (h i) ih

theorem movePoint (g : Perm) (l : Label) : actCode g (point l) = point (rename g l) := by
  classical
  ext k
  change (if (rename g).symm k = relevel l 0 then (1:ℝ) else 0) =
    if k = relevel (rename g l) 0 then 1 else 0
  rw [Equiv.symm_apply_eq]
  rfl

variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]

inductive FromBlock (T : Table U W) (F : Code → Flag U) (s : Finset ℕ) :
    ∀ {n}, U n → Prop
  | zero (k) : FromBlock T F s (T.zero k)
  | all (k) : FromBlock T F s (T.all k)
  | gen {a} (p : ℝ) : On s a → FromBlock T F s (F a p)
  | meet {k} {a b : U k} : FromBlock T F s a → FromBlock T F s b → FromBlock T F s (T.meet a b)
  | join {k} {a b : U k} : FromBlock T F s a → FromBlock T F s b → FromBlock T F s (T.join a b)
  | push {k j} {a : U k} (t : Fin j → Fin k → ℚ) :
      FromBlock T F s a → FromBlock T F s (T.push t a)
  | pull {k j} {a : U j} (t : Fin j → Fin k → ℚ) :
      FromBlock T F s a → FromBlock T F s (T.pull t a)

def triple (s : Bool) := ∑ j : Fin 3, point (mark j.val s 0)

/-- A fixed score geometry. No harmonic rows, padding, CLT, test
feasibility or approximate replication appear in these hypotheses.
Its existence from the upstream mixed-alphabet representation is external. -/
structure Base (T : Table U W) where
  zero : ∀ k, T.r (T.zero k) = 0
  F : Code → Flag U
  anti : ∀ {s a}, On s a → Antitone fun p => T.raw (F a p)
  full : T.raw (T.all 1) ≤ T.raw (F 0 0)
  hom : ∀ {s a} {c : ℝ}, On s a → 0 < c → ∀ p, F (c • a) p = F a (p/c)
  sum : ∀ {s t a b}, Disjoint s t → On s a → On t b →
    ∀ p q : ℝ, T.raw (F a p) ⊓ T.raw (F b q) ≤ T.raw (F (a+b) (p+q))
  combine : Flag U → Flag U → Flag U
  plus_eq : ∀ {s t a b}, Disjoint s t → On s a → On t b →
    F (a+b) = combine (F a) (F b)
  move : Perm → Motion T
  act : ∀ g a p, (move g).f (F a p) = F (actCode g a) p
  gate : ∀ s, F (actCode SignedOrbit.gate (triple s)) = F (triple s)
  prod : ∀ {s t : Finset ℕ} {k j} {a : U k} {b : U j},
    Disjoint s t → FromBlock T F s a → FromBlock T F t b → T.r (T.box a b) = T.r a * T.r b
  law : Code → Code → Measure Plane
  cuts : ∀ {s a b}, On s a → On s b → Measures T (F a) (F b) (law a b)
  origin : law 0 0 = Measure.dirac 0
  add : ∀ {s t a b c d}, Disjoint s t → On s a → On s b → On t c → On t d →
    law (a+c) (b+d) = plus (law a b) (law c d)
  diagonal : ∀ {s a}, On s a → ∀ {c d : ℝ}, 0 ≤ c → 0 ≤ d →
    law (c • a) (d • a) = atom ((law a a).map Prod.fst) c d
  P : Bool → Measure Plane
  [prob : ∀ s, IsProbabilityMeasure (P s)]
  first : ∀ s, (∫ z, z.1 ∂P s) = 0
  unit : ∀ s, (∫ z, z.1^2 ∂P s) = 1
  other : ∀ s, (∫ z, z.2^2 ∂P s) = 1
  dist : ∀ s, (∫ z, (z.1-z.2)^2 ∂P s) = 4
  single : ∀ l, (law (point l) (point l)).map Prod.fst = (P l.sign).map Prod.fst
  dual : ∀ (g : Perm) (j : ℕ) (s : Bool) (c : ℝ), 0 ≤ c →
    law (c • point (rename g (mark j s 0))) (c • point (rename g (mark j (!s) 0))) =
      (P s).map (fun z => (c*z.1,c*z.2))

attribute [instance] Base.prob

#print axioms movePoint
#print axioms onSum
end
end Graviterra.Seed
