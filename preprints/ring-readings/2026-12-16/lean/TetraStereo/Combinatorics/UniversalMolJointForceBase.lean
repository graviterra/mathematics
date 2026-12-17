import TetraStereo.Combinatorics.UniversalStereo
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Exact side lengths and squared lengths from stereochemical rows

Read a distance in either direction from an exact bond or nonbond
interval. An exact diagonal dot product supplies a squared length
without implying its square root is rational. Missing or open endpoints
never count as an equality. When several rows give values, taking the
minimum makes the scan independent of the row order even on infeasible
inputs. Consistency is checked separately.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open HexagonStrip HexagonCage.Runtime
open scoped InnerProductSpace

namespace DistanceRows

def least : Option ℚ → Option ℚ → Option ℚ
  | none,b => b
  | a,none => a
  | some a,some b => some (min a b)

private theorem least_swap (a b c : Option ℚ) :
    least a (least b c) = least b (least a c) := by
  cases a <;> cases b <;> cases c <;> simp [least,min_comm,min_left_comm]

private theorem least_mem {a b : Option ℚ} {r : ℚ}
    (h : least a b = some r) : a = some r ∨ b = some r := by
  rcases a with _|a
  · exact .inr h
  rcases b with _|b
  · exact .inl h
  change some (min a b) = some r at h
  rcases le_total a b with hab|hab
  · exact .inl ((congrArg some (min_eq_left hab)).symm.trans h)
  exact .inr ((congrArg some (min_eq_right hab)).symm.trans h)

variable {A : Type}

def gather (e : A → Meter (Option ℚ)) : List A → Meter (Option ℚ)
  | [] => unitOp none
  | a::as => (e a).both (gather e as) least

theorem gather_steps (e : A → Meter (Option ℚ)) (as : List A) :
    (gather e as).steps = cells as (fun a => (e a).steps) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [gather,Meter.both,ih]
    simp only [cells,List.map_cons,List.sum_cons]
    omega

theorem gather_mem (e : A → Meter (Option ℚ)) (as : List A) {r : ℚ}
    (h : (gather e as).out = some r) : ∃ a ∈ as, (e a).out = some r := by
  induction as with
  | nil => contradiction
  | cons a as ih =>
    rcases least_mem (a := (e a).out) (b := (gather e as).out) h with hit|tail
    · exact ⟨a,List.mem_cons_self,hit⟩
    obtain ⟨b,hb,eq⟩ := ih tail
    exact ⟨b,List.mem_cons_of_mem _ hb,eq⟩

theorem gather_perm (e : A → Meter (Option ℚ)) {as bs : List A} (h : as.Perm bs) :
    (gather e as).out = (gather e bs).out := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [gather,Meter.both,ih]
  | swap => exact least_swap _ _ _
  | trans _ _ ih jk => exact ih.trans jk

theorem gather_congr {e g : A → Meter (Option ℚ)} (as : List A)
    (h : ∀ a, (e a).out = (g a).out) :
    (gather e as).out = (gather g as).out := by
  induction as <;> simp_all only [gather,Meter.both]

def fixed (b : Band) : Option ℚ :=
  match b.lower with
  | none => none
  | some q => if b = Band.exactly q then some q else none

theorem fixed_sound {b : Band} {r : ℚ} {x : ℝ} (h : fixed b = some r)
    (ok : b.contains x) : x = (r : ℝ) := by
  unfold fixed at h
  split at h
  · contradiction
  rename_i q _
  split at h
  · rename_i eq
    rw [← Option.some.inj h]
    exact (Band.exactly_iff _ _).mp (eq ▸ ok)
  contradiction

variable {n : ℕ}

def pair (i j a b : Fin n) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)

instance (i j a b : Fin n) : Decidable (pair i j a b) := by unfold pair; infer_instance

theorem pair_rev (i j a b : Fin n) : pair i j a b ↔ pair j i a b := by
  unfold pair
  tauto

theorem pair_norm (p : Fin n → V) {i j a b : Fin n} (h : pair i j a b) :
    ‖p i - p j‖ = ‖p a - p b‖ := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact norm_sub_rev _ _

/-- In squared mode, diagonal dot rows may contribute directly. -/
def direct (sq : Bool) (i j : Fin n) : Constraint (Fin n) → Option ℚ
  | .bond a b d | .nonbond a b d =>
    if pair i j a b then (fixed d).map fun q => if sq then q^2 else q else none
  | .dot a x b d => if sq = true ∧ a = b ∧ pair i j a x then fixed d else none
  | _ => none

theorem direct_sound (sq : Bool) (i j : Fin n) (p : Fin n → V) (c : Constraint (Fin n))
    (ok : c.Holds p) {r : ℚ} (h : direct sq i j c = some r) :
    (if sq then ‖p i - p j‖^2 else ‖p i - p j‖) = (r : ℝ) := by
  cases c with
  | bond a b d | nonbond a b d =>
    rw [direct] at h
    split at h
    · rename_i hit
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [pair_norm p hit,fixed_sound hq ok]
      cases sq <;> simp
    contradiction
  | dot a x b d =>
    rw [direct] at h
    split at h
    · rename_i hit
      obtain ⟨rfl,rfl,same⟩ := hit
      rw [if_pos rfl,pair_norm p same,← real_inner_self_eq_norm_sq]
      exact fixed_sound h ok
    contradiction
  | bend | hand | alkene | disjoint => contradiction

def sideM (cs : List (Constraint (Fin n))) (sq : Bool) (i j : Fin n) : Meter (Option ℚ) :=
  if i = j then unitOp (some 0) else gather (fun c => unitOp (direct sq i j c)) cs

def sideCost (m : ℕ) (i j : Fin n) := if i = j then 1 else loop m 1

theorem sideM_steps (cs : List (Constraint (Fin n))) (sq : Bool) (i j : Fin n) :
    (sideM cs sq i j).steps = sideCost cs.length i j := by
  unfold sideM sideCost
  split
  · rfl
  simp only [gather_steps,unitOp,cells_const]

theorem sideM_sound (cs : List (Constraint (Fin n))) (sq : Bool) (i j : Fin n)
    (p : Fin n → V) (hp : Realizes cs p) {r : ℚ} (h : (sideM cs sq i j).out = some r) :
    (if sq then ‖p i - p j‖^2 else ‖p i - p j‖) = (r : ℝ) := by
  unfold sideM at h
  split at h
  · rename_i eq
    have e : (0 : ℚ) = r := Option.some.inj h
    simp [eq,← e]
  obtain ⟨c,hc,eq⟩ := gather_mem _ _ h
  exact direct_sound sq i j p c (hp.2 c hc) eq

theorem sideM_perm {cs ds : List (Constraint (Fin n))} (h : cs.Perm ds)
    (sq : Bool) (i j : Fin n) : (sideM cs sq i j).out = (sideM ds sq i j).out := by
  unfold sideM
  split
  · rfl
  exact gather_perm _ h

theorem sideM_rev (cs : List (Constraint (Fin n))) (sq : Bool) (i j : Fin n) :
    (sideM cs sq i j).out = (sideM cs sq j i).out := by
  unfold sideM
  by_cases h : i = j
  · subst i; rfl
  rw [if_neg h,if_neg (Ne.symm h)]
  apply gather_congr
  intro c
  cases c <;> simp only [unitOp,direct,pair_rev i j]

assert_kernel_only gather_steps
assert_kernel_only gather_mem
assert_kernel_only gather_perm
assert_kernel_only gather_congr
assert_kernel_only fixed_sound
assert_kernel_only pair_norm
assert_kernel_only direct_sound
assert_kernel_only sideM_steps
assert_kernel_only sideM_sound
assert_kernel_only sideM_perm
assert_kernel_only sideM_rev

end DistanceRows

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
