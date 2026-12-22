import TetraStereo.Gaussian.MatrixSlotsRank
import TetraStereo.Gaussian.MatrixSlotsCover
import TetraStereo.Gaussian.MatrixSlotsSchedule

/-!
# Graviterra — simultaneous unital matrix systems on the original space

At each binary branch and every positive size we obtain matrix units.
The diagonal sum is exactly one on the quotient because the projection
onto the common leftover rows has vanishing normalized rank. Distinct
branches commute, and so do different sizes on a single branch.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Hat Shear Filter
open scoped Topology

def code (a : Branch) (k : ℕ) (i j : Fin (k+1)) : Family :=
  fun n => token (depth n) (scale (depth n)) a k i j

def missing : Family := fun n => select (spill (depth n) (scale (depth n)))

lemma lifted_unit {S : Hat.System} {J : Type} [Fintype J] (T : J → Operators S)
    (R : Operators S) (z : liftEnd S R = 0)
    (h : ∀ᶠ n in atTop, (∑ i, T i n) + R n = 1) :
    (∑ i, liftEnd S (T i)) = 1 := by
  have e : liftEnd S ((∑ i, T i) + R) = 1 := by
    rw [← map_one (liftEnd S)]
    apply lift_agree
    filter_upwards [h] with n hn
    rw [Pi.add_apply,Finset.sum_apply]
    exact hn
  rw [map_add,map_sum,z] at e
  exact AddMonoidHom.ext fun x => (add_zero _).symm.trans (DFunLike.congr_fun e x)

def Full {V J : Type} [AddCommGroup V] [Fintype J] (T : J → AddMonoid.End V)
    (R : AddMonoid.End V) := (∑ i, T i) + R = 1

lemma frame_sum {V : Type} [AddCommGroup V] (I : Type) {J : Type} [Fintype J]
    (T : J → AddMonoid.End V) (R : AddMonoid.End V) (h : Full T R) :
    (∑ i, repeatFrame I (T i)) + repeatFrame I R = 1 := by
  unfold Full at h
  rw [← map_sum,← map_add,h,map_one]

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

theorem projection_vanish (A : ∀ n, Finset (Bits (depth n)))
    (h : Tendsto (fun n => ((A n).card : ℝ) / 2^(depth n)) (along (gaussian I u hu)) (𝓝 0)) :
    operation I u hu (fun n => select (A n)) = 0 := by
  apply (liftEnd_zero_iff _ _).mpr
  apply h.congr
  intro n
  exact ((repeat_size I (slotMap (available n) (select (A n)))).trans
    (project_size (available n) (A n))).symm

theorem missing_zero : operation I u hu missing = 0 :=
  projection_vanish I u hu (fun n => spill (depth n) (scale (depth n)))
    ((spill_negligible.comp (tendsto_add_atTop_nat 1)).mono_left hu)

def entry (a : Branch) (k : ℕ) (i j : Fin (k+1)) :=
  operation I u hu (code a k i j)

theorem product (a : Branch) (k : ℕ) (i j l s : Fin (k+1)) :
    entry I u hu a k i j * entry I u hu a k l s =
      if j = l then entry I u hu a k i s else 0 := by
  unfold entry
  rw [operation_mul]
  by_cases e : j = l
  · rw [if_pos e]
    apply congrArg (operation I u hu)
    funext n p
    exact (token_prod (depth n) (scale (depth n)) a k i j l s p).trans (if_pos e)
  rw [if_neg e,← operation_zero I u hu]
  apply congrArg (operation I u hu)
  funext n p
  exact (token_prod (depth n) (scale (depth n)) a k i j l s p).trans (if_neg e)

theorem commute (a c : Branch) (k l : ℕ) (ne : a ≠ c ∨ k ≠ l)
    (i j : Fin (k+1)) (s t : Fin (l+1)) :
    entry I u hu a k i j * entry I u hu c l s t =
      entry I u hu c l s t * entry I u hu a k i j := by
  unfold entry
  rw [operation_mul,operation_mul]
  apply operation_eventually
  have he : ∀ᶠ n in atTop, start (scale (depth n)) a ≠ start (scale (depth n)) c ∨ k ≠ l := by
    rcases ne with e|e
    · exact ((tendsto_add_atTop_nat 1).eventually (separates e)).mono fun _ v => .inl v
    exact Eventually.of_forall fun _ => .inr e
  filter_upwards [he] with n hn
  exact funext (token_commute (depth n) _ a c k l hn i j s t)

lemma mask_cover {N m : ℕ} (b : N ≤ m) (r : ℕ) (a : Branch) (k : ℕ) (h : k < r)
    (A : Fin (k+1) → Mask (Bits N)) (B : Mask (Bits N))
    (ht : ∀ i, A i = token N r a k i i)
    (hr : B = select (spill N r)) :
    Full (fun i => slotMap b (A i)) (slotMap b B) := by
  rw [funext ht,hr]
  exact cover b r a k h

lemma diagonal_sum (a : Branch) (k n r : ℕ) (h : k < r)
    (T : Fin (k+1) → Family) (R : Family)
    (ht : ∀ i, T i n = token (depth n) r a k i i)
    (hr : R n = select (spill (depth n) r)) :
    (∑ i, ops I u hu (T i) n) + ops I u hu R n = 1 := by
  refine frame_sum I (fun i => single (T i) n) (single R n) ?_
  unfold single
  exact mask_cover (available n) r a k h (fun i => T i n) (R n) ht hr

theorem unit (a : Branch) (k : ℕ) :
    (∑ i, entry I u hu a k i i) = 1 := by
  refine lifted_unit (S := gaussian I u hu) (fun i => ops I u hu (code a k i i)) (ops I u hu missing)
    (missing_zero I u hu) ?_
  have he : ∀ᶠ n in atTop, k < scale (depth n) :=
    (growing.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop k)
  filter_upwards [he] with n hn
  exact diagonal_sum I u hu a k n (scale (depth n)) hn
    (fun i => code a k i i) missing (fun _ => rfl) rfl

#print axioms lifted_unit
#print axioms projection_vanish
#print axioms missing_zero
#print axioms product
#print axioms commute
#print axioms frame_sum
#print axioms mask_cover
#print axioms diagonal_sum
#print axioms unit

end Graviterra.MatrixSlots
