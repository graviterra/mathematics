import TetraStereo.Combinatorics.UniversalMolJointRenameFilter
import TetraStereo.Combinatorics.UniversalMolJointRoot
import TetraStereo.Combinatorics.UniversalMolCollision

/-!
# Exact joint replay of any rationally specified pair of poses

One algebraic witness is chosen for the whole pair. This preserves
equalities between poses, even when individually approximating each
pose by a nearby replay would destroy the equality.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Collision
open HexagonStrip HexagonCage Universal Identify Moment

variable {n : ℕ}

def joined (p q : Fin n → V) : Twin (Fin n) → ℝ := Sum.elim (encode p) (encode q)

def motion (G : Scheme n) : Formula (Twin (Fin n)) :=
  Formula.any G.moves fun g => Formula.all (labels n) fun j =>
    .eq ((feature j).rename Sum.inl) ((feature (act g j)).rename Sum.inr)

theorem motion_iff (G : Scheme n) (p q : Fin n → V) :
    (motion G).Holds (joined p q) ↔ Related G p q := by
  simp only [motion,Formula.holds_any,Formula.holds_all,Formula.Holds,Expr.eval_rename,
    joined,Function.comp_def,Sum.elim_inl,Sum.elim_inr,feature_eval,decode_encode,act_values,
    labels_full,true_implies,Related,← values_iff,funext_iff]

variable (cs : List (Constraint (Fin n))) (g : Formula (Twin (Fin n)))

def pair : Formula (Twin (Fin n)) :=
  .and ((query cs).rename Sum.inl) (.and ((query cs).rename Sum.inr) g)

theorem pair_iff (p q : Fin n → V) :
    (pair cs g).Holds (joined p q) ↔ Realizes cs p ∧ Realizes cs q ∧ g.Holds (joined p q) := by
  simp only [pair,Formula.Holds,Formula.holds_rename,joined,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,query,compile_iff _ _ _ List.mem_finRange,decode_encode]

def sites (n : ℕ) := (namesM (coordinates (List.finRange n))).out

theorem full (n : ℕ) : ∀ i, i ∈ sites n :=
  names_cover _ (covers_coordinates _ List.mem_finRange)

def extract := Choice.extract (sites n) (pair cs g)

theorem checked {r} (h : extract cs g = some r) :
    Choice.verify (sites n) (pair cs g) r = true :=
  Choice.extract_verified (full n) h

def Algebraic (p : Fin n → V) : Prop := ∀ i j, IsAlgebraic ℚ (p i j)

theorem replay {p q : Fin n → V} (hp : Realizes cs p) (hq : Realizes cs q)
    (ok : g.Holds (joined p q)) :
    ∃ r u v, extract cs g = some r ∧ Choice.States r (joined u v) ∧
      Algebraic u ∧ Algebraic v ∧ Replays cs u ∧ Replays cs v ∧ g.Holds (joined u v) := by
  have sat : (pair cs g).Sat := ⟨_,(pair_iff cs g p q).mpr ⟨hp,hq,ok⟩⟩
  obtain ⟨r,found,⟨x,hx,_⟩,good⟩ := (Choice.extract_exact (full n) _).mp sat
  obtain ⟨fit,alg⟩ := good x hx
  let u := decode (x ∘ Sum.inl)
  let v := decode (x ∘ Sum.inr)
  have e : joined u v = x := by funext i; rcases i with ⟨a,b⟩|⟨a,b⟩ <;> rfl
  obtain ⟨hu,hv,hit⟩ := (pair_iff cs g u v).mp (by rwa [e])
  have a : Algebraic u := fun i j => alg (.inl (i,j))
  have b : Algebraic v := fun i j => alg (.inr (i,j))
  exact ⟨r,u,v,found,by rwa [e],a,b,(replays_iff _ _).mpr ⟨hu,alg_table a⟩,
    (replays_iff _ _).mpr ⟨hv,alg_table b⟩,hit⟩

assert_kernel_only motion_iff
assert_kernel_only pair_iff
assert_kernel_only full
assert_kernel_only checked
assert_kernel_only replay

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Collision
