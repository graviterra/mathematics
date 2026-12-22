import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefLowerSegments

/-!
# Exact finite tests on a union of isolated axes

A sample is exact for the anchored test precisely when every axis has
two distinct sampled points off the anchor. Each destination can supply
such a point on at most one axis. The lower bound concerns this test.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus.Isolation

open Set
open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}
  {E : OrthonormalBasis (Fin n) ℝ X} {k t : Fin n → ℝ} {S : Finset X}
  {x y : X} {B : ℝ} {i : Fin n}

def points (E : OrthonormalBasis (Fin n) ℝ X) (x : X) (S : Finset X) (i : Fin n) :
    Finset X := S.filter fun y => ⟪E i,y-x⟫_ℝ ≠ 0

theorem sparse (hs : (points E x S i).card ≤ 1) :
    ∃ a : ℝ, ∀ y ∈ S, ⟪E i,y-x⟫_ℝ = 0 ∨ ⟪E i,y-x⟫_ℝ = a := by
  classical
  obtain ⟨z,hz⟩ := Finset.card_le_one_iff_subset_singleton.mp hs
  refine ⟨⟪E i,z-x⟫_ℝ,fun y hy => or_iff_not_imp_left.mpr fun h => ?_⟩
  rw [Finset.mem_singleton.mp (hz (Finset.mem_filter.mpr ⟨hy,h⟩))]

variable [FiniteDimensional ℝ X]

theorem Isolates.axis (r : Isolates k t) (hy : y ∈ cloud (force E k) (range t) x B)
    (hi : ⟪E i,y-x⟫_ℝ ≠ 0) : y-x = ⟪E i,y-x⟫_ℝ • E i := by
  obtain ⟨j,u,_,he⟩ := r.cloud_iff.mp hy
  rcases eq_or_ne i j with rfl|hne
  · rw [he,real_inner_smul_right,E.inner_eq_one,mul_one]
  · exact (hi (by rw [he,real_inner_smul_right,E.inner_eq_zero hne,mul_zero])).elim

theorem Isolates.count (r : Isolates k t)
    (hs : ∀ y ∈ S, y ∈ cloud (force E k) (range t) x B)
    (hp : ∀ i, 1 < (points E x S i).card) : 2 * n ≤ S.card := by
  classical
  have dis : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (points E x S) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hy
    apply (Finset.mem_filter.mp hy').2
    rw [r.axis (hs y hm) hi,real_inner_smul_right,E.inner_eq_zero hij.symm,mul_zero]
  have sub : Finset.univ.biUnion (points E x S) ⊆ S := by
    intro y hy
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp h).1
  refine le_trans ?_ (Finset.card_le_card sub)
  rw [Finset.card_biUnion dis]
  calc
    2 * n = ∑ _ : Fin n, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hp i

/-- A short sample always accepts a spurious unit direction. -/
theorem Isolates.false_positive (r : Isolates k t)
    (hs : ∀ y ∈ S, y ∈ cloud (force E k) (range t) x B) (hc : S.card < 2 * n) :
    ∃ d : X, ‖d‖ = 1 ∧ d ∉ missed (force E k) (range t) ∧
      ∃ a : ℝ, ∀ y ∈ S, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a := by
  have h : ¬∀ i, 1 < (points E x S i).card := fun hp => hc.not_ge (r.count hs hp)
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine ⟨E i,E.norm_eq_one i,?_,sparse (le_of_not_gt hi)⟩
  rw [r.missed_eq,mem_singleton_iff]
  exact norm_ne_zero_iff.mp (by simp)

/-- A complete characterization for samples in this cloud. -/
theorem Isolates.exact_iff (r : Isolates k t)
    (hs : ∀ y ∈ S, y ∈ cloud (force E k) (range t) x B) :
    (∀ d : X, d ∈ missed (force E k) (range t) ↔
      ∃ a : ℝ, ∀ y ∈ S, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a) ↔
      ∀ i, 1 < (points E x S i).card := by
  rw [r.missed_eq]
  constructor
  · intro h i
    by_contra! hc
    have he := mem_singleton_iff.mp ((h (E i)).mpr (sparse hc))
    have hu := E.norm_eq_one i
    simp [he] at hu
  · intro hp d
    constructor
    · rintro rfl
      exact ⟨0,fun y _ => Or.inl (inner_zero_left _)⟩
    · rintro ⟨a,ha⟩
      have hz (i : Fin n) : ⟪d,E i⟫_ℝ = 0 := by
        obtain ⟨y,hy,z,hz,ne⟩ := Finset.one_lt_card.mp (hp i)
        obtain ⟨hy,py⟩ := Finset.mem_filter.mp hy
        obtain ⟨hz,pz⟩ := Finset.mem_filter.mp hz
        have ey := r.axis (hs y hy) py
        have ez := r.axis (hs z hz) pz
        by_contra h
        have eq : ⟪E i,y-x⟫_ℝ * ⟪d,E i⟫_ℝ = ⟪E i,z-x⟫_ℝ * ⟪d,E i⟫_ℝ := by
          have hy' := ha y hy
          have hz' := ha z hz
          rw [ey,real_inner_smul_right] at hy'
          rw [ez,real_inner_smul_right] at hz'
          exact (hy'.resolve_left (mul_ne_zero py h)).trans
            (hz'.resolve_left (mul_ne_zero pz h)).symm
        apply ne
        exact sub_left_inj.mp (ey.trans (by rw [mul_right_cancel₀ h eq,← ez]))
      have hz' (i : Fin n) : ⟪E i,d⟫_ℝ = 0 := (real_inner_comm _ _).trans (hz i)
      change d = 0
      rw [← E.sum_repr' d]
      simp [hz']

assert_kernel_only sparse
assert_kernel_only Isolates.axis
assert_kernel_only Isolates.count
assert_kernel_only Isolates.false_positive
assert_kernel_only Isolates.exact_iff

end TetraStereo.Engine.RingSaddle.Passage.Refocus.Isolation
end
