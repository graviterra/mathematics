import TetraStereo.Combinatorics.UniversalRecoverIntrinsic
import TetraStereo.Combinatorics.UniversalRecoverGeometry

/-! # Cyclic recurrence, unlabeled starts and spatial periods

A probe remembers two consecutive positions. Launch every ordered pair
whose colors differ. The times at which all probes read their starting
colors agree exactly with the allowed cyclic shifts of the regular placement.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic

open Function Defect
open Choice Choice.Orbit Choice.Orbit.Exchange Choice.Orbit.Exchange.Bands
open Choice.Orbit.Exchange.Bands.UnitRing

variable {n p : ℕ} {w : ZMod n → Bool} {x : ℕ → Bool}

def tick (a b : ZMod n) (t : ℕ) := a + (t : ZMod n) * (b-a)

def advance (z : ZMod n × ZMod n) := (z.2, 2*z.2-z.1)

def Echo (w : ZMod n → Bool) (t : ℕ) :=
  ∀ a b, w a ≠ w b → w (tick a b t) = w a

theorem advance_iterate (a b : ZMod n) (t : ℕ) :
    advance^[t] (a,b) = (tick a b t,tick a b (t+1)) := by
  induction t with
  | zero => simp [tick]
  | succ t ih =>
    rw [iterate_succ_apply',ih]
    apply Prod.ext
    · rfl
    simp only [advance,tick,Nat.cast_succ]
    ring

/-- Includes translations with u = 1 and reflections with u = -1. -/
theorem tick_affine (u c a b : ZMod n) (t : ℕ) :
    tick (u*a+c) (u*b+c) t = u * tick a b t + c := by
  unfold tick
  ring

theorem advance_affine (u c a b : ZMod n) (t : ℕ) :
    advance^[t] (u*a+c,u*b+c) =
      Prod.map (fun i => u*i+c) (fun i => u*i+c) (advance^[t] (a,b)) := by
  rw [advance_iterate,advance_iterate,tick_affine,tick_affine]
  rfl

theorem echo_affine (w : ZMod n → Bool) (t : ℕ) (u c : ZMod n)
    (onto : Surjective (fun i => u*i+c)) :
    Echo (fun i => w (u*i+c)) t ↔ Echo w t := by
  constructor
  · intro e i j
    obtain ⟨a,rfl⟩ := onto i
    obtain ⟨b,rfl⟩ := onto j
    rw [tick_affine]
    exact e a b
  intro e a b h
  simpa only [tick_affine] using e (u*a+c) (u*b+c) h

theorem echo_translate (w : ZMod n → Bool) (t : ℕ) (c : ZMod n) :
    Echo (fun i => w (i+c)) t ↔ Echo w t := by
  simpa using echo_affine w t 1 c (fun i => ⟨i-c,by simp⟩)

theorem echo_reflect (w : ZMod n → Bool) (t : ℕ) (c : ZMod n) :
    Echo (fun i => w (c-i)) t ↔ Echo w t := by
  rw [show (fun i => w (c-i)) = (fun i => w (-1*i+c)) by funext i; congr 1; ring]
  exact echo_affine w t (-1) c (fun i => ⟨c-i,by ring⟩)

/-- A direct finite decision procedure that samples exactly the launch rule. -/
def checkEcho (w : ZMod n → Bool) (t : ℕ) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b =>
    decide (w a ≠ w b → w (tick (n := n) a b t) = w a)

/-- Replace the pair scan by one pass over the sites. -/
def checkShift (w : ZMod n → Bool) (t : ℕ) : Bool :=
  (List.range n).all fun i => decide (w ((i : ZMod n) + t) = w i)

variable [NeZero n]

theorem checkEcho_iff (w : ZMod n → Bool) (t : ℕ) :
    checkEcho w t = true ↔ Echo w t := by
  simp only [checkEcho,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h i j
    simpa using h i.val i.val_lt j.val j.val_lt
  exact fun e a _ b _ => e a b

theorem echo_iff (w : ZMod n → Bool) (t : ℕ) :
    Echo w t ↔ Periodic w (t : ZMod n) := by
  change Returns w (AddMonoidHom.mulLeft (t : ZMod n)) ↔ _
  rw [returns_iff]
  constructor
  · intro h a
    simpa using h a 1
  intro h a d
  obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective d
  simpa only [AddMonoidHom.coe_mulLeft,mul_comm (t : ZMod n)] using h.nat_mul i a

theorem checkShift_iff (w : ZMod n → Bool) (t : ℕ) :
    checkShift w t = true ↔ Echo w t := by
  rw [echo_iff]
  simp only [checkShift,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h i
    simpa using h i.val i.val_lt
  exact fun h i _ => h i

theorem checkShift_eq (w : ZMod n → Bool) (t : ℕ) : checkShift w t = checkEcho w t := by
  exact Bool.eq_iff_iff.mpr ((checkShift_iff w t).trans (checkEcho_iff w t).symm)

theorem echo_moves (hn : 3 ≤ n) (mix : Mixed w) (t : ℕ) :
    Echo w t ↔ Moves (marking n) (admissible n) (shape w 1) (step n ^ t) :=
  (echo_iff w t).trans (moves_iff hn mix t).symm

theorem echo_primitive (hd : p ∣ n) (h : Primitive p x) (t : ℕ) :
    Echo (register n x) t ↔ p ∣ t :=
  (echo_iff _ t).trans (primitive_period hd h)

theorem echo_period (mix : Mixed w) :
    ∃! p : ℕ, 2 ≤ p ∧ p ∣ n ∧ Primitive p (unfoldRing w) ∧ ∀ t, Echo w t ↔ p ∣ t := by
  obtain ⟨p,⟨lb,hd,h⟩,_⟩ := least_period mix
  refine ⟨p,⟨lb,hd,h,fun t => ?_⟩,fun _ e => e.2.2.1.unique h⟩
  simpa only [register_unfold] using echo_primitive hd h t

assert_kernel_only advance_iterate
assert_kernel_only tick_affine
assert_kernel_only advance_affine
assert_kernel_only echo_affine
assert_kernel_only echo_translate
assert_kernel_only echo_reflect
assert_kernel_only checkEcho_iff
assert_kernel_only echo_iff
assert_kernel_only checkShift_iff
assert_kernel_only checkShift_eq
assert_kernel_only echo_moves
assert_kernel_only echo_primitive
assert_kernel_only echo_period
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
