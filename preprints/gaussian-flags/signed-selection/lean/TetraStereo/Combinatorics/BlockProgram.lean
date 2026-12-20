import TetraStereo.Combinatorics.PairProgram
import TetraStereo.Combinatorics.RankBoxes

/-! Generate every matrix product equation on disjoint supports. Columns
and rows are rational inverse images, even for zero-size matrices. -/
namespace Graviterra.BlockProgram
open RankForcing RankForcing.Table BoxTerms
variable {Λ : Type} {m n p : ℕ}

def onBlock (S : Finset ℕ → Λ → Prop) (b : Finset ℕ) : ∀ {n}, Term Λ n → Prop
  | _, .zero _ | _, .all _ => True
  | _, .gen l => S b l
  | _, .join x y | _, .meet x y => onBlock S b x ∧ onBlock S b y
  | _, .push _ x | _, .pull _ x => onBlock S b x

def pulls (a : Term Λ m) : List (Fin m → Fin p → ℚ) → Term Λ p
  | [] => .all p
  | t::ts => .meet (.pull t a) (pulls a ts)

def matrix (a : Term Λ m) (b : Term Λ n) : Term Λ (m*n) :=
  .meet (pulls a (List.ofFn (columns m n))) (pulls b (List.ofFn (rows m n)))

variable (S : Finset ℕ → Λ → Prop)

def products : Products Λ := fun a b d =>
  (∃ I J, Disjoint I J ∧ onBlock S I a.2 ∧ onBlock S J b.2) ∧
  d = ⟨_,matrix a.2 b.2⟩

variable (R : Term.Rules Λ Term.Valid)
local notation "T" => Term.universal R

theorem pull_eq (a : Term Λ m) (ts : List (Fin m → Fin p → ℚ)) :
    pulls a ts = (T).everyPull a ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (Term.meet (.pull t a)) ih

theorem matrix_eq (a : Term Λ m) (b : Term Λ n) : matrix a b = (T).box a b := by
  unfold matrix
  rw [pull_eq R,pull_eq R]
  rfl

variable {S R} {I J : Finset ℕ}

theorem factor (ind : Independent (products S) R) (dis : Disjoint I J)
    {a : Term Λ m} {b : Term Λ n} (ha : onBlock S I a) (hb : onBlock S J b) :
    (T).r ((T).box a b) = (T).r a * (T).r b := by
  rw [← matrix_eq]
  exact ind ⟨_,a⟩ ⟨_,b⟩ ⟨_,matrix a b⟩ ⟨⟨I,J,dis,ha,hb⟩,rfl⟩

/-- The disjoint blocks may change at every approximation stage. -/
theorem independentLimits (ind : Independent (products S) R)
    (a : (T).Seq m) (b : (T).Seq n)
    (h : ∀ k, ∃ I J, Disjoint I J ∧ onBlock S I (a.val k) ∧ onBlock S J (b.val k)) :
    let r := (T).seqTable.representation
    let B := boxSpace (r.rel a) (r.rel b)
    r.rel ((T).seqTable.box a b) = B ∧
      ∀ c : (T).Seq (m*n), r.rel c = B →
        (T).seqTable.r c = (T).seqTable.r a * (T).seqTable.r b := by
  apply (T).representedBox
  intro k
  obtain ⟨I,J,dis,ha,hb⟩ := h k
  exact factor ind dis ha hb

#print axioms matrix_eq
#print axioms factor
#print axioms independentLimits
end Graviterra.BlockProgram
