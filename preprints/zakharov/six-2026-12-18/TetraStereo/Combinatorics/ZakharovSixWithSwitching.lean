import TetraStereo.Combinatorics.ZakharovSixExposure
import TetraStereo.Combinatorics.UniversalPathLoop

/-!
# The cycle test on the comparisons left after protecting a subspace

This wrapper imports the molecular path theorem directly. A local row
may simply separate a comparison, or it may come from an affine reading
that is nonconstant along the proposed subspace. No constraint is
imposed by comparisons outside the exposed family.
-/

namespace Zakharov.Six
open TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
variable {B : Type} {n h k : ℕ} {K : Type} [Field K] [CharZero K]
  {S : B → Finset (Fin n)} {b : B → Fin n → ℚ} {g : B → B → ℚˣ}

def Touches (S : B → Finset (Fin n)) (a c : B) : Prop :=
  ∃ i, i ∈ S a ∧ i ∈ S c

/-- Consistency of the nonzero rational multipliers around all loops
gives a row on the entire label set, even for disconnected patches. -/
theorem switching_row (bal : Balanced (Touches S) g)
    (matchRows : ∀ a c i, i ∈ S a → i ∈ S c → b a i = (g a c : ℚ) * b c i) :
    ∃ r : Fin n → ℚ, ∀ a, ∃ t : ℚ, t ≠ 0 ∧ ∀ i ∈ S a, r i = t * b a i := by
  classical
  obtain ⟨T,hT⟩ := closure_iff.mp bal
  have ex (i : Fin n) : ∃ q : ℚ, ∀ a, i ∈ S a → q = (T a : ℚ) * b a i := by
    by_cases hi : ∃ a, i ∈ S a
    · obtain ⟨a,ha⟩ := hi
      refine ⟨(T a : ℚ) * b a i, fun c hc => ?_⟩
      rw [matchRows a c i ha hc, hT a c ⟨i,ha,hc⟩, Units.val_mul, mul_assoc]
    exact ⟨0,fun a ha => (hi ⟨a,ha⟩).elim⟩
  choose r hr using ex
  exact ⟨r,fun a => ⟨_,(T a).ne_zero,fun i hi => hr i a hi⟩⟩

/-- Either the row separates immediately, or it represents a covector
on the local relations which is nonzero somewhere in V. -/
def Handles (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (V : Submodule K (Fin k → K)) (w : Comparison (Fin n)) (b : Fin n → ℚ) : Prop :=
  (∑ i, delta w i * b i) ≠ 0 ∨
    ∃ f : Module.Dual K (Fin k → K), (∃ v ∈ V, f v ≠ 0) ∧
      ∀ d, OnBase X (used w) d → f (weight Y d) = ((∑ i, d i * b i : ℚ) : K)

variable {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (k+1) → K}
  {V : Submodule K (Fin (k+1) → K)}

/-- Only exposed comparisons need patches. All overlaps between retained
patches must still match, including labels also used elsewhere. -/
theorem exchange_switching (adm : Admissible X Y) (hv : V ≠ ⊥)
    (bal : Balanced (Touches S) g)
    (matchRows : ∀ a c i, i ∈ S a → i ∈ S c → b a i = (g a c : ℚ) * b c i)
    (cover : ∀ w, Exposed X Y V w → ∃ a, used w ⊆ S a ∧ Handles X Y V w (b a)) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  obtain ⟨r,hr⟩ := switching_row bal matchRows
  have adm' : Admissible (augmented X r) Y := restrict_base adm (fun _ _ h => augmented_base h)
  have safe (w) (hw : Exposed (augmented X r) Y V w) : False := by
    obtain ⟨a,ha,hb⟩ := cover w hw.forget
    obtain ⟨t,ht,he⟩ := hr a
    have zero (d) (hd : OnBase (augmented X r) (used w) d) : (∑ i, d i * b a i) = 0 := by
      apply (mul_eq_zero.mp (show t * (∑ i, d i * b a i) = 0 from ?_)).resolve_left ht
      rw [Finset.mul_sum, ← (augmented_weight hd.2.2).2]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ used w
      · rw [he i (ha hi), mul_left_comm]
      rw [hd.1 i hi, zero_mul, zero_mul, mul_zero]
    rcases hb with ne|⟨f,⟨v,mem,nz⟩,hf⟩
    · exact ne (zero _ (delta_base w _ hw.1))
    exact nz (hw.2.1 f (fun d hd => by
      rw [hf d (augmented_base hd), zero d hd, Rat.cast_zero]) v mem)
  obtain ⟨_,_,_,_,_,hu⟩ := compress_inside adm' hv safe
  exact ⟨r,_,hu⟩

theorem six_switching {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}
    {V : Submodule K (Fin 2 → K)} (adm : Admissible X Y) (hv : V ≠ ⊥)
    (bal : Balanced (Touches S) g)
    (matchRows : ∀ a c i, i ∈ S a → i ∈ S c → b a i = (g a c : ℚ) * b c i)
    (cover : ∀ w, Exposed X Y V w → ∃ a, used w ⊆ S a ∧ Handles X Y V w (b a)) :
    n ≤ L 6 := by
  obtain ⟨_,_,hu⟩ := exchange_switching adm hv bal matchRows cover
  exact six_one hu

assert_kernel_only switching_row
assert_kernel_only exchange_switching
assert_kernel_only six_switching
#print axioms Zakharov.Six.six_switching

end Zakharov.Six
