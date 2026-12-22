import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSurveySchedule
import TetraStereo.Engine.RingRotorRefLowerPrimes

/-! # A fixed scalar oscillator can need arbitrarily many sampled times -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.TimeTest
open Set Endpoint Refocus Isolation Census Real
variable {n : ℕ}

def duration (i : Fin n) := frequency i * (2 * π)
def slow (i : Fin n) : ℝ := 1 / oddPrime i

theorem swap (i j : Fin n) : slow i * duration j = frequency j * lag i := by
  unfold slow duration lag
  ring

theorem misses (i : Fin n) : sin (slow i * duration i) ≠ 0 := by
  rw [swap]; exact active i

theorem essential (i : Fin n) {M : Set ℝ} (hs : M ⊆ range (duration (n := n)))
    (hi : duration i ∉ M) : ¬ Decides (Spring.force 1) (range (duration (n := n))) M := by
  have hp : 1 < (oddPrime i : ℝ) := by exact_mod_cast (show 1 < oddPrime i by have := large i; omega)
  have hk : 0 < slow i := by unfold slow; positivity
  have hl : slow i < 1 := (div_lt_one (by linarith : (0:ℝ) < oddPrime i)).mpr hp
  intro d
  have all := d (Spring.force (slow i)) (Spring.potential (slow i))
    (Spring.complete hk.ne') (Spring.smooth _) (Spring.work _)
  have time (t : ℝ) (ht : t ∈ M) :
      (Spring.complete (one_ne_zero : (1:ℝ) ≠ 0)).atTime t =
        (Spring.complete hk.ne').atTime t := by
    obtain ⟨j,rfl⟩ := hs ht
    have ne : i ≠ j := by rintro rfl; contradiction
    have a : cos (1 * duration j) = 1 := by rw [one_mul]; exact cos_nat_mul_two_pi _
    have b : cos (slow i * duration j) = 1 := by rw [swap]; exact returns i j ne
    have u := sin_eq_zero_iff_cos_eq.mpr (Or.inl a)
    have v := sin_eq_zero_iff_cos_eq.mpr (Or.inl b)
    funext ⟨x,p⟩
    rw [Spring.phase (one_ne_zero : (1:ℝ) ≠ 0),Spring.phase hk.ne',Spring.position,Spring.position,Spring.velocity,Spring.velocity,
      u,v,a,b]
    simp
  have eq : observation (Spring.force 1) M = observation (Spring.force (slow i)) M := by
    unfold observation
    rw [phase_travel _ _ (Spring.smooth _) (Spring.smooth _) time]
  have bad := (Spring.identify hk.ne' (misses i) (subset_closure (mem_range_self i))
    (Spring.work 1) (all.mpr eq).symm).1
  have z := congrFun bad 1
  unfold Spring.force at z
  nlinarith [mul_pos hk (sub_pos.mpr hl)]

theorem all_needed (n : ℕ) :
    ∃ L : Finset ℝ, L.card = n ∧ (∀ t ∈ L, 0 < t) ∧
      ∀ M ⊆ (↑L : Set ℝ), Decides (Spring.force 1) (↑L : Set ℝ) M → M = ↑L := by
  classical
  have inj : Function.Injective (duration (n := n)) := by
    intro i j he
    by_contra ne
    apply misses i
    rw [he,swap]
    exact sin_eq_zero_iff_cos_eq.mpr (.inl (returns i j ne))
  refine ⟨Finset.univ.image duration,by rw [Finset.card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact mul_pos ((prime_schedule n).frequency i) (by positivity)
  simp only [Finset.coe_image,Finset.coe_univ,image_univ]
  intro M hm d
  refine Set.Subset.antisymm hm ?_
  rintro t ⟨i,rfl⟩
  by_contra h
  exact essential i hm h d

assert_kernel_only swap
assert_kernel_only misses
assert_kernel_only essential
assert_kernel_only all_needed
end TetraStereo.Engine.RingSaddle.Passage.TimeTest
end
