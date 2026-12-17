import TetraStereo.Combinatorics.UniversalMolJointRenameReps
import TetraStereo.Combinatorics.UniversalMolJointSpread

/-!
# Comparing two algebraic codes without returning to space

Use the coordinate polynomials shared by all valid labelled poses.
Both arguments must belong to the support. A single permutation has
to work for every squared distance and every ordered volume together.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage

variable {n : ℕ}

def act (g : Fin n → Fin n) : Feature n → Feature n
  | .inl (i,j) => .inl (g i,g j)
  | .inr ((a,b),c,d) => .inr ((g a,g b),g c,g d)

theorem act_values (g : Fin n → Fin n) (p : Fin n → V) (j : Feature n) :
    values p (act g j) = values (p ∘ g) j := by
  rcases j with ⟨i,j⟩|⟨⟨a,b⟩,c,d⟩ <;> rfl

def compareRow (gs : List (Fin n → Fin n)) (js : List (Feature n))
    (d : Feature n → Scalar) : Formula (Fin 2) :=
  Formula.any gs fun g => Formula.all js fun j =>
    .eq ((d j).rename fun _ => 0) ((d (act g j)).rename fun _ => 1)

def lower (gs : List (Fin n → Fin n)) (js : List (Feature n))
    (s : Formula Unit) (d : Feature n → Scalar) : Formula (Fin 2) :=
  .and (s.rename fun _ => 1) (.and (.lt (.var 1) (.var 0)) (compareRow gs js d))

def keep (gs : List (Fin n → Fin n)) (js : List (Feature n))
    (s : Formula Unit) (d : Feature n → Scalar) : Formula Unit :=
  .and s (.not ((eliminate 1 (lower gs js s d)).rename fun _ => ()))

variable (G : Scheme n) (cs : List (Constraint (Fin n)))

def sectionRow : Formula Unit := keep G.moves (labels n) (support cs) (packet cs).decode

def Best (p : Fin n → V) : Prop :=
  Realizes cs p ∧ ∀ q, Realizes cs q → Related G p q → probe cs p ≤ probe cs q

theorem match_iff (fin : FinitePoses cs) {p q : Fin n → V}
    (hp : Realizes cs p) (hq : Realizes cs q) {ρ : Fin 2 → ℝ}
    (a : ρ 0 = probe cs p) (b : ρ 1 = probe cs q) :
    (compareRow G.moves (labels n) (packet cs).decode).Holds ρ ↔ Related G p q := by
  simp only [compareRow,Formula.holds_any,Formula.holds_all,Formula.Holds,
    Expr.eval_rename,Function.comp_def,a,b,recover cs fin hp,recover cs fin hq,act_values,
    labels_full,true_implies,Related,← values_iff,funext_iff]

theorem section_iff (fin : FinitePoses cs) (x : ℝ) :
    (sectionRow G cs).Holds (fun _ => x) ↔ ∃ p, Best G cs p ∧ probe cs p = x := by
  rw [sectionRow,keep,Formula.Holds,Formula.Holds,Formula.holds_rename,eliminate_iff,
    support_iff]
  have step (x y : ℝ) :
      let ρ := Function.update (fun _ : Fin 2 => x) 1 y
      (lower G.moves (labels n) (support cs) (packet cs).decode).Holds ρ ↔
        (∃ q, Realizes cs q ∧ probe cs q = y) ∧ y < x ∧
          (compareRow G.moves (labels n) (packet cs).decode).Holds ρ := by
    simp [lower,Formula.holds_rename,Function.comp_def,Function.update,support_iff]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,no⟩
    refine ⟨p,⟨hp,?_⟩,rfl⟩
    intro q hq rel
    exact le_of_not_gt fun lt => no ⟨probe cs q,(step _ _).mpr
      ⟨⟨q,hq,rfl⟩,lt,(match_iff G cs fin hp hq (by simp [probe]) (by simp [probe])).mpr rel⟩⟩
  rintro ⟨p,⟨hp,h⟩,rfl⟩
  refine ⟨⟨p,hp,rfl⟩,?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨⟨q,hq,rfl⟩,lt,mt⟩ := (step _ _).mp hy
  exact lt.not_ge (h q hq ((match_iff G cs fin hp hq (by simp [probe]) (by simp [probe])).mp mt))

assert_kernel_only act_values
assert_kernel_only match_iff
assert_kernel_only section_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
