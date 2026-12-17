import TetraStereo.Combinatorics.UniversalMolJointRenameCollision
import TetraStereo.Combinatorics.UniversalEnergyTopology

/-!
# A criterion for testing separation entirely on exact replays

Only the equality relation of the proposed measurement needs a formula.
Its values may lie in any type. Every failure of separation has a
witness pair of algebraic coordinates accepted by the replay checker.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Collision
open HexagonStrip HexagonCage Universal Identify Moment

variable {n : ℕ} {β : Type} {cs : List (Constraint (Fin n))} {f : (Fin n → V) → β}

def Definable (cs : List (Constraint (Fin n))) (f : (Fin n → V) → β) : Prop :=
  ∃ g : Formula (Twin (Fin n)), ∀ p q, Realizes cs p → Realizes cs q →
    (g.Holds (joined p q) ↔ f p = f q)

theorem transfer (G : Scheme n) (h : Definable cs f)
    {p q : Fin n → V} (hp : Realizes cs p) (hq : Realizes cs q)
    (equal : f p = f q) (diff : ¬ Related G p q) :
    ∃ u v, Replays cs u ∧ Replays cs v ∧ Algebraic u ∧ Algebraic v ∧
      f u = f v ∧ ¬ Related G u v := by
  obtain ⟨g,rule⟩ := h
  obtain ⟨_,u,v,_,_,a,b,hu,hv,hit⟩ :=
    replay cs (g.and (motion G).not) hp hq
      ⟨(rule p q hp hq).mpr equal,fun e => diff ((motion_iff _ _ _).mp e)⟩
  exact ⟨u,v,hu,hv,a,b,(rule u v ((replays_iff _ _).mp hu).1
    ((replays_iff _ _).mp hv).1).mp hit.1,fun e => hit.2 ((motion_iff _ _ _).mpr e)⟩

theorem separation_iff (G : Scheme n) (h : Definable cs f) :
    (∀ p q, Realizes cs p → Realizes cs q → f p = f q → Related G p q) ↔
    ∀ p q, Replays cs p → Replays cs q → Algebraic p → Algebraic q →
      f p = f q → Related G p q := by
  refine ⟨fun sep p q hp hq _ _ =>
    sep p q ((replays_iff _ _).mp hp).1 ((replays_iff _ _).mp hq).1,?_⟩
  intro sep p q hp hq eq
  by_contra ne
  obtain ⟨u,v,hu,hv,a,b,e,neg⟩ := transfer G h hp hq eq ne
  exact neg (sep u v hu hv a b e)

theorem expr_definable (cs : List (Constraint (Fin n))) (e : Expr (Coord (Fin n))) :
    Definable cs (fun p => e.eval (encode p)) := by
  refine ⟨.eq (e.rename Sum.inl) (e.rename Sum.inr),fun p q _ _ => ?_⟩
  simp only [Formula.Holds,Expr.eval_rename,joined,Function.comp_def,Sum.elim_inl,Sum.elim_inr]

theorem expr_continuous (e : Expr (Coord (Fin n))) :
    Continuous (fun p => e.eval (encode p)) := by
  apply (Energy.continuous_eval e).comp
  apply continuous_pi
  rintro ⟨i,j⟩
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp
    (continuous_apply (A := fun _ : Fin n => V) i)

assert_kernel_only transfer
assert_kernel_only separation_iff
assert_kernel_only expr_definable
assert_kernel_only expr_continuous

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Collision
