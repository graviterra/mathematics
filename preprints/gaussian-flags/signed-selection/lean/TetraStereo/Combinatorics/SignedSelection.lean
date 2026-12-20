import TetraStereo.Combinatorics.SignedOrbit
import TetraStereo.Combinatorics.TermReplication
import Mathlib.Probability.Distributions.Gaussian.Real

/-! A common signed program on the actual bit universe. Positive cuts
belong to half partitions and negative cuts to pairings. Every block
placement must preserve both the block and complement relations. -/
namespace Graviterra.SignedSelection
open SignedOrbit BoxTree BoxTerms RankForcing RankForcing.Table RankClauses
  MeasureTheory ProbabilityTheory Set
noncomputable section
variable {n : ℕ}

abbrev Rules := Term.Rules Label Term.Valid

def agrees (b : Finset ℕ) (x y : World) : Prop := ∀ i ∈ b, x i = y i
def outside (b : Finset ℕ) (x y : World) : Prop := ∀ i ∉ b, x i = y i

structure Placement where
  count : ℕ
  source : Fin count → Finset ℕ
  separate : Pairwise (fun i j => Disjoint (source i) (source j))
  copies : Fin count → ℕ
  positive : ∀ i, 0 < copies i
  target : (Σ i, Fin (copies i)) → Finset ℕ
  fresh : Pairwise (fun i j => Disjoint (target i) (target j))
  send : (Σ i, Fin (copies i)) → Perm
  input : ∀ i x y, agrees (source i.1) x y ↔ agrees (target i) ((send i).val x) ((send i).val y)
  rest : ∀ i x y, outside (source i.1) x y ↔ outside (target i) ((send i).val x) ((send i).val y)
  block : Label → Fin count
  common : ∀ l l', l.sign = l'.sign → l.partition = l'.partition → block l = block l'

def relevel (l : Label) (p : ℚ) : Label := {l with threshold := p}

def Placement.axis (P : Placement) (l : Label) (k : Fin (P.copies (P.block l))) :
    CopyGrid.Axis Label :=
  fun p => .gen (rename (P.send ⟨P.block l,k⟩) (relevel l p))

def Placement.plan (P : Placement) : CopyGrid.Plan Label where
  levels := Label.threshold
  rows l := List.ofFn (P.axis l)

def Placement.applies (P : Placement) (a : Term Label n) :=
  BlockProgram.onBlock (fun _ l => Supported (P.source (P.block l)) l) ∅ a

def cut (g : Perm) (i : ℕ) (s : Bool) (q : ℚ) : Term Label 1 :=
  .gen (rename g (mark i s q))

def gateGrid (s : Bool) (g : Perm) :=
  GateLimit.grid (cut g 0 s) (cut g 1 s) (cut g 2 s)

def intersection (s : Bool) (m : ℕ) : Term Label 1 :=
  .meet (gateGrid s 1 m) (gateGrid s gate m)

def std := gaussianReal 0 1
def same (a b : Term Label n) := near a b 1 1 0

/-- The sign applies to the reading. Every cut tests an upper tail. -/
inductive ask : Clause Label → Prop where
  | relabel (g : Perm) {k : ℕ} (a : Term Label k) {d}
      (h : d ∈ same (Term.rename (rename g) a) a) : ask d
  | nested (g : Perm) (i : ℕ) (s : Bool) (p q : ℚ) (le : p ≤ q) {d}
      (h : d ∈ same (.meet (cut g i s q) (cut g i s p)) (cut g i s q)) : ask d
  | marginal (g : Perm) (i : ℕ) (s : Bool) (p : ℚ) {d}
      (h : d ∈ fixMass (cut g i s p) (std.real (Ici (p:ℝ)))) : ask d
  | opposite (g : Perm) (i : ℕ) (p q : ℚ) {d}
      (h : d ∈ fixMass (.meet (cut g i true p) (cut g i false q))
        (std.real (Icc (p:ℝ) (-(q:ℝ))))) : ask d
  | median (s : Bool) (m : ℕ) (hm : 0 < m) {d}
      (h : d ∈ near (intersection s m) (.all 1) (2*m*m) (m*m) (12+12*m)) : ask d
  | replica (P : Placement) {k : ℕ} (a : Term Label k) (ha : P.applies a)
      (m : ℕ) (hm : 0 < m) {d} (h : d ∈ CopyGrid.tests P.plan a m) : ask d

def requests : Set (Clause Label) := {d | ask d}
def disjointBoxes := BlockProgram.products Supported

def median (R : Rules) (s : Bool) (g : Perm) :=
  GateLimit.median R (cut g 0 s) (cut g 1 s) (cut g 2 s)

structure Output (R : Rules) : Prop where
  boxes : Independent disjointBoxes R
  action : ∀ g : Perm, rename g ∈ Term.rankPermutations R
  nested : ∀ g i s p q, p ≤ q →
    R.r (.meet (cut g i s q) (cut g i s p)) = R.r (cut g i s q)
  marginal : ∀ g i s p, R.r (cut g i s p) = std.real (Ici (p:ℝ))
  opposite : ∀ g i p q, R.r (.meet (cut g i true p) (cut g i false q)) =
    std.real (Icc (p:ℝ) (-(q:ℝ)))
  both : ∀ s, (Term.universal R).seqTable.size (median R s 1 ⊓ median R s gate) = 1/2
  replicate : ∀ (P : Placement) {k : ℕ} (a : Term Label k), P.applies a →
    (Term.universal R).seqTable.r (CopyGrid.substitute P.plan R a) = R.r a

variable {R : Rules}

theorem equality {a b : Term Label n} (h : ∀ d ∈ same a b, ok R d) : R.r a = R.r b := by
  have m := readNear (a := a) (b := b) (u := 1) (v := 1) (w := 0) h
  simpa [sub_eq_zero] using m

theorem mesh (h : ∀ d ∈ requests, ok R d) (s : Bool) (m : ℕ) (hm : 0 < m) :
    |R.r (intersection s m) - 1/2| ≤ 6/(m:ℝ)^2 + 6/(m:ℝ) := by
  have g := readNear (R := R) (a := intersection s m) (b := .all 1)
    (u := 2*m*m) (v := m*m) (w := 12+12*m)
    (fun d hd => h d (.median s m hm hd))
  rw [R.norm] at g
  push_cast at g
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(m:ℝ)^2 by positivity)).mp
  rw [show 2*(m:ℝ)^2 * (6/(m:ℝ)^2 + 6/(m:ℝ)) = 12+12*(m:ℝ) by field_simp; ring]
  rw [← abs_of_pos (show 0 < 2*(m:ℝ)^2 by positivity),← abs_mul]
  convert g using 2
  ring

theorem output (ind : Independent disjointBoxes R) (h : ∀ d ∈ requests, ok R d) :
    Output R where
  boxes := ind
  action g := by
    intro k a
    exact equality fun d hd => h d (.relabel g a hd)
  nested g i s p q le := equality fun d hd => h d (.nested g i s p q le hd)
  marginal g i s p := readMass measureReal_nonneg fun d hd => h d (.marginal g i s p hd)
  opposite g i p q := readMass measureReal_nonneg fun d hd => h d (.opposite g i p q hd)
  both s := GateLimit.half R _ _ _ _ _ _ (mesh h s)
  replicate P _ a ha := CopyGrid.replicate P.plan R a
    (fun m hm d hd => h d (.replica P a ha m hm hd))

abbrev program (e : Code Label) := family e disjointBoxes requests

def feasible : Prop := ∀ (e : Code Label) (c : Tests),
  PairTests.Lists c (program e) → (∀ j, c j ∈ program e) → Approximate (caps e) c

theorem exactTable : feasible ↔ ∃ R, Independent disjointBoxes R ∧ ∀ d ∈ requests, ok R d := by
  constructor
  · intro f
    obtain ⟨e⟩ := BoxTerms.countable (Λ := Label)
    obtain ⟨c,h,k⟩ := enumerate e disjointBoxes requests
    exact (RankClauses.equivalent h k).mp (f e c h k)
  · exact fun s e c h k => (RankClauses.equivalent h k).mpr s

theorem build (f : feasible) : ∃ R, Output R := by
  obtain ⟨R,h,k⟩ := exactTable.mp f
  exact ⟨R,output h k⟩

#print axioms mesh
#print axioms output
#print axioms exactTable
#print axioms build
end
end Graviterra.SignedSelection
