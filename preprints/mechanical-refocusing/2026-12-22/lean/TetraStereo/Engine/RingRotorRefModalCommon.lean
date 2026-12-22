import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalTest

/-! # Profile recovery at a common linearization from one-velocity data alone -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem vandermonde (s : Finset ℝ) (w : ℝ → ℝ)
    (hz : ∀ j < s.card, ScaleMoments.moment s w j = 0) :
    ∀ u ∈ s, w u = 0 := by
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hz
    have zero := ih (fun u => w u * (u-a)) (by
      intro j hj
      have eq : ScaleMoments.moment s (fun u => w u * (u-a)) j =
          ScaleMoments.moment (insert a s) w (j+1) - a*ScaleMoments.moment (insert a s) w j := by
        simp only [ScaleMoments.moment,Finset.sum_insert ha,Finset.mul_sum,mul_add,
          add_sub_add_comm,← Finset.sum_sub_distrib]
        rw [show w a * a^(j+1) - a * (w a * a^j) = 0 by ring,zero_add]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [eq,hz _ (by omega),hz _ (by omega),mul_zero,sub_zero])
    have away (u : ℝ) (hu : u ∈ s) : w u = 0 :=
      (mul_eq_zero.mp (zero u hu)).resolve_right
        (sub_ne_zero.mpr (ne_of_mem_of_not_mem hu ha))
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · have h := hz 0 (by omega)
      simpa [ScaleMoments.moment,Finset.sum_insert ha,Finset.sum_eq_zero away] using h
    exact away u hu

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem same_two (hr : ∀ i, (I i ∪ K i).card ≤ n)
    (h : ∀ j < n, ∀ i, mom I e i j = mom K f i j) : Same I e K f := by
  apply same_of_mass
  intro i u
  let s := I i ∪ K i
  by_cases hu : u ∈ s
  · apply sub_eq_zero.mp
    apply vandermonde s (fun v => mass I e i v - mass K f i v) _ u hu
    intro j hj
    have eq := h j (lt_of_lt_of_le hj (hr i)) i
    rw [← padded e i s Finset.subset_union_left,← padded f i s Finset.subset_union_right] at eq
    simpa only [ScaleMoments.moment,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr eq
  · simp only [s,Finset.mem_union,not_or] at hu
    simp [mass, hu.1,hu.2]

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem same_one (hr : ∀ i, (I i).card ≤ r)
    (h : ∀ j < 2*r+1, ∀ i, mom I e i j = mom K f i j) : Same I e K f := by
  apply same_of_mass
  intro i
  exact (balance (I := I) (e := e) (K := K) (f := f) (i := i)
    ((Finset.card_filter_le _ _).trans (hr i))
    (fun j hj => h j (by omega) i)).resolve_right (not_lt.mpr (h (2*r) (by omega) i).ge)

theorem field_eq (he : Valid J I e) (hf : Valid J K f) (cn : near I e H = near K f P)
    (hs : Same I e K f) : field I e H = field K f P := by
  funext x
  have eq := hs.linear he hf H P x
  rw [cn,sub_self] at eq
  have e := congrFun (hs.nonlinear he hf H P) x
  simp only [Pi.sub_apply,sub_eq_zero.mp eq.symm] at e
  exact sub_left_injective e

theorem common (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
    (rank : ∀ j < n, RankAt J (near I e H) j)
    (hr : ∀ i, (I i ∪ K i).card ≤ n)
    (hj : Strip (2*n) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|)) :
    field I e H = field K f P ∧ Same I e K f := by
  have a := same_two hr (moments he hf hh hp cn hn rank hj)
  exact ⟨field_eq he hf cn a,a⟩

assert_kernel_only vandermonde
assert_kernel_only same_two
assert_kernel_only same_one
assert_kernel_only field_eq
assert_kernel_only common
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
