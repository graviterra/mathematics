import TetraStereo.Combinatorics.UniversalMolJointDichotomy
import TetraStereo.Combinatorics.UniversalMolJointInverse

/-!
# One polynomial and one decoder for a finite set of proper poses

Only the accepted rank varies. The reciprocal expressions are built
once using the whole polynomial. Each accepted rank is a valid input
to the ordinary single-pose verifier.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonStrip HexagonCage Moment Lens.Transport

open Axis
variable {n : ℕ}

structure Book (n : ℕ) where
  polynomial : List ℚ
  ranks : List ℕ
  w : Word (Fin n) Scalar
  r : Scalar
  s : Scalar

def Book.reads (b : Book n) (p : Fin n → V) (j : ℕ) :=
  j ∈ b.ranks ∧ ∃ t, Represents (b.polynomial,j) t ∧ Proper p (b.w.eval t).coords

def Book.Complete (b : Book n) (cs : List (Constraint (Fin n))) : Prop :=
  b.ranks.Nodup ∧
  (∀ j ∈ b.ranks, (rootM cs b.w b.r b.s (b.polynomial,j)).out = true) ∧
  (∀ p, Realizes cs p → ∃! j, b.reads p j) ∧
  ∀ p j t, b.reads p j → Represents (b.polynomial,j) t → Generates p t

theorem Book.Complete.all_replay {cs : List (Constraint (Fin n))} {b : Book n}
    (h : b.Complete cs) (p : Fin n → V) (fit : Realizes cs p) : Replays cs p := by
  obtain ⟨j,⟨m,t,ht,pr⟩,_⟩ := h.2.2.1 p fit
  exact ⟨_,_,_,_,_,h.2.1 j m,ht,pr⟩

theorem Book.Complete.realizes {cs : List (Constraint (Fin n))} {b : Book n}
    (h : b.Complete cs) (p : Fin n → V) : Realizes cs p ↔ ∃ j, b.reads p j := by
  refine ⟨fun fit => (h.2.2.1 p fit).exists,?_⟩
  rintro ⟨j,m,t,ht,pr⟩
  obtain ⟨u,⟨hu,fit⟩,_⟩ := rootM_sound _ _ _ _ _ (h.2.1 j m)
  rw [hu.unique ht] at fit
  exact (transport_pose pr cs).mpr fit

variable (cs : List (Constraint (Fin n)))

/-- A literal scale has a literal reciprocal. In particular the empty
and single-site cases do not need to project the constant scale 1. -/
def reciprocal (c : RootCode) (e : Scalar) : Scalar :=
  match e with
  | .rat q => .rat q⁻¹
  | _ => inverse c e

theorem reciprocal_all {c : RootCode} {t : ℝ} (h : t ∈ realRoots c.1) (e : Scalar) :
    (reciprocal c e).eval (fun _ => t) = (e.eval (fun _ => t))⁻¹ := by
  cases e with
  | rat q => exact Rat.cast_inv q
  | _ => exact inverse_all (c := c) h _

def carrier : RootCode := (cutCoeffs (support cs),0)

def catalogue (w : Word (Fin n) Scalar) : Book n :=
  let c := carrier cs
  ⟨c.1,Sheets.scalarRanks (support cs),w,reciprocal c w.d,reciprocal c w.h⟩

def Uniform (w : Word (Fin n) Scalar) := ∀ p, Realizes cs p →
  0 < (w.eval (probe cs p)).d ∧ 0 < (w.eval (probe cs p)).h ∧
    Proper p (w.eval (probe cs p)).coords

variable {cs} {w : Word (Fin n) Scalar} {p : Fin n → V} {j : ℕ}

theorem listed (member : j ∈ (catalogue cs w).ranks) :
    ∃ q, Realizes cs q ∧ Represents ((carrier cs).1,j) (probe cs q) := by
  obtain ⟨t,mem,h⟩ := (Sheets.rankAccept_iff (support cs) _ j).mp
    (List.mem_filter.mp member).2
  obtain ⟨q,ok,rfl⟩ := (support_iff cs t).mp mem
  exact ⟨q,ok,h⟩

theorem index_of (fin : FinitePoses cs) (fit : Realizes cs p) :
    rootRank (carrier cs).1 (probe cs p) ∈ (catalogue cs w).ranks := by
  have mem := (support_iff cs _).mpr ⟨p,fit,rfl⟩
  exact List.mem_toFinset.mp ((Sheets.scalarRanks_bijection _ (support_finite cs fin)).mapsTo mem)

theorem listed_value (fin : FinitePoses cs) (ok : Uniform cs w)
    (h : (catalogue cs w).reads p j) {t : ℝ} (ht : Represents ((carrier cs).1,j) t) :
    Realizes cs p ∧ probe cs p = t := by
  obtain ⟨q,fit,hq⟩ := listed h.1
  obtain ⟨u,hu,pr⟩ := h.2
  change Proper p (w.eval u).coords at pr
  rw [hu.unique hq] at pr
  have e := (ok q fit).2.2
  have hp := (transport_pose pr cs).mpr ((transport_pose e cs).mp fit)
  have same := (values_iff _ _).mp (((values_iff _ _).mpr pr).trans ((values_iff _ _).mpr e).symm)
  exact ⟨hp,((same_probe_iff cs fin hp fit).mpr same).trans (hq.unique ht)⟩

theorem catalogue_complete (fin : FinitePoses cs) (ok : Uniform cs w) :
    (catalogue cs w).Complete cs := by
  refine ⟨List.nodup_range.filter _,?_,?_,?_⟩
  · intro j m
    obtain ⟨q,fit,hq⟩ := listed m
    obtain ⟨d,h,pr⟩ := ok q fit
    apply (rootM_iff _ _ _ _ _).mpr
    refine ⟨_,hq,(uniFormula_iff cs w _ _ _).mpr ⟨d,h,?_,?_,(transport_pose pr cs).mp fit⟩⟩
    · change w.d.eval _ * (reciprocal (carrier cs) w.d).eval _ = 1
      rw [reciprocal_all (c := carrier cs) hq.1]
      exact mul_inv_cancel₀ d.ne'
    · change w.h.eval _ * (reciprocal (carrier cs) w.h).eval _ = 1
      rw [reciprocal_all (c := carrier cs) hq.1]
      exact mul_inv_cancel₀ h.ne'
  · intro p fit
    have root := support_root cs fin ((support_iff cs _).mpr ⟨p,fit,rfl⟩)
    refine ⟨_,⟨index_of fin fit,_,⟨root,rfl⟩,(ok p fit).2.2⟩,fun j hj => ?_⟩
    obtain ⟨t,ht,_⟩ := hj.2
    rw [(listed_value fin ok hj ht).2]
    exact ht.2.symm
  intro p j t h ht
  obtain ⟨fit,rfl⟩ := listed_value fin ok h ht
  exact generates cs fin fit

assert_kernel_only Book.Complete.all_replay
assert_kernel_only Book.Complete.realizes
assert_kernel_only reciprocal_all
assert_kernel_only listed
assert_kernel_only index_of
assert_kernel_only listed_value
assert_kernel_only catalogue_complete
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
