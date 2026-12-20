import TetraStereo.HollowFactor

/-!
# Sharp volume threshold for hollow lattice projections

The upper bound uses maximality to find lattice marks in proper images.
Here we check that hypothesis directly and apply the resulting bound to
all enlargements to recover maximality at the threshold. The proof does
not invoke a finiteness theorem.
-/
open Set MeasureTheory
namespace Hollow
open Diameter Simplex Marked
variable {d k : ℕ} {P Q : Set (Space d)}

def Projects (P : Set (Space d)) : Prop :=
  ∃ h : Space d →ₗ[ℝ] Space (d - 1), h '' Diameter.Lattice d = Diameter.Lattice (d - 1) ∧
    Disjoint (Diameter.Lattice (d - 1)) (interior (h '' P))

theorem Projects.subset (proj : Projects Q) (sub : P ⊆ Q) : Projects P := by
  obtain ⟨h, onto, miss⟩ := proj
  exact ⟨h, onto, miss.mono_right (interior_mono (image_mono sub))⟩

theorem maximal_not_projects (p : MaximalPoly 1 P) (hd : 1 ≤ d) : ¬ Projects P := by
  rintro ⟨h, onto, miss⟩
  obtain ⟨z, hz, hi⟩ := p.projection h onto (by omega)
  exact disjoint_left.mp miss hz (by simpa using hi)

theorem mark_exists (exc : ¬ Projects P) {j : ℕ} (lt : j < d)
    (g : Space d →ₗ[ℝ] Space j) (onto : g '' Diameter.Lattice d = Diameter.Lattice j) :
    ∃ z ∈ Diameter.Lattice j, z ∈ interior (g '' P) := by
  by_contra! miss
  exact exc (factor_image lt g onto (disjoint_left.mpr miss))

theorem exceptional_last (hd : 2 ≤ d) (p : LatticePolytope P)
    (full : (interior P).Nonempty) (hol : Disjoint (Diameter.Lattice d) (interior P))
    (exc : ¬ Projects P)
    (big : (f 1 (d - 1) : ℝ)^2 ≤ (d.factorial : ℝ) * volume.real P) :
    HasRank P (d - 1) := by
  classical
  have no : ¬ NoSmallImage P :=
    fun h => (strict_of_no_small_image hd p full hol h).not_ge big
  unfold NoSmallImage at no
  push Not at no
  obtain ⟨i, ip, idim, u, hu, sm⟩ := no
  obtain ⟨y, hy, iy⟩ := mark_exists exc idim u hu
  have hi : HasRank P i := ⟨ip, idim, u, hu, y, hy, iy, Or.inl sm⟩
  have maxrank : ∃ k, HasRank P k ∧ ∀ j, k < j → ¬ HasRank P j := by
    refine ⟨Nat.findGreatest (HasRank P) d, Nat.findGreatest_spec idim.le hi, ?_⟩
    exact fun j up hj => up.not_ge (Nat.le_findGreatest hj.2.1.le hj)
  obtain ⟨k, r, top⟩ := maxrank
  by_cases eq : k = d - 1
  · rwa [← eq]
  obtain ⟨kp, kd, g, onto, a, el⟩ := r
  have higher : ∀ j, k < j → j < d → ∀ v : Space d →ₗ[ℝ] Space j,
      v '' Diameter.Lattice d = Diameter.Lattice j → (f 1 j : ℝ) < (j.factorial : ℝ) * volume.real (v '' P) := by
    intro j kj jd v hv
    by_contra! small
    obtain ⟨z, hz, iz⟩ := mark_exists exc jd v hv
    exact top j kj ⟨by omega, jd, v, hv, z, hz, iz, Or.inl small⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le kd.le
  obtain ⟨z, hz, hg⟩ := show a ∈ g '' Diameter.Lattice (k+n) by rw [onto]; exact el.1
  have mh : Disjoint (Diameter.Lattice (k+n)) (interior (move P z)) := by
    rw [move_interior, disjoint_left]
    rintro _ hx ⟨w, hw, rfl⟩
    exact disjoint_left.mp hol (show w ∈ Diameter.Lattice (k+n) by simpa using lattice_add hx hz) hw
  apply (top (k+1) (by omega) (move_back hz ?_)).elim
  apply translated_advance (move_poly p hz) _ mh kp (by omega) g onto
  · rw [move_image, hg]
    exact el.zero
  · intro j kj jn v hv
    rw [move_image, move_vol]
    exact higher j kj jn v hv
  · rwa [move_vol]
  · rw [move_interior]
    exact full.image _

theorem exceptional_volume {P : Set (Space (k+1))} (hk : 1 ≤ k) (p : LatticePolytope P)
    (full : (interior P).Nonempty) (hol : Disjoint (Diameter.Lattice (k+1)) (interior P))
    (exc : ¬ Projects P) :
    ((k+1).factorial : ℝ) * volume.real P ≤ (f 1 k : ℝ)^2 := by
  by_cases big : (f 1 k : ℝ)^2 ≤ ((k+1).factorial : ℝ) * volume.real P
  · have r : HasRank P k := exceptional_last (by omega) p full hol exc big
    obtain ⟨kp,_,g,onto,a,el⟩ := r
    have first := el.first kp (lattice_image p g onto)
    obtain ⟨e,he,grid,vol⟩ := split_projection g onto
    have hi : e '' interior P = interior (e '' P) :=
      e.toContinuousLinearEquiv.toHomeomorph.image_interior P
    have ff : (interior (e '' P)).Nonempty := by rw [← hi]; exact full.image _
    have hh : Disjoint (Diameter.Lattice k ×ˢ Diameter.Lattice 1) (interior (e '' P)) := by
      rw [← hi,← grid,disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
      exact disjoint_left.mp hol hx (e.injective eq ▸ hy)
    have be : base (e '' P) = g '' P := by simp only [base,image_image,he]
    rw [← be] at el first
    have le := terminal_at (K := e '' P) (p.compact.image e.toContinuousLinearEquiv.continuous) (p.convex.linear_image e.toLinearMap)
      ff hh el.1 el.2.1 first
    have bb : volume.real (e '' P) = volume.real P := by rw [measureReal_def,vol]; rfl
    rwa [bb] at le
  exact (lt_of_not_ge big).le

theorem eq_of_full_inclusion (p : LatticePolytope P) (q : LatticePolytope Q)
    (full : (interior P).Nonempty) (sub : P ⊆ Q) (le : volume.real Q ≤ volume.real P) :
    Q = P := by
  have qf := full.mono (interior_mono sub)
  have inc : interior Q ⊆ P := by
    intro x hx
    by_contra miss
    have pos : 0 < volume (Q \ P) :=
      ((isOpen_interior.sdiff p.compact.isClosed).measure_pos volume
        (show (interior Q \ P).Nonempty from ⟨x, hx, miss⟩)).trans_le
          (measure_mono (diff_subset_diff_left interior_subset))
    have lt : 0 < volume.real (Q \ P) :=
      ENNReal.toReal_pos pos.ne' (measure_mono diff_subset |>.trans_lt q.compact.measure_lt_top).ne
    rw [measureReal_diff sub p.compact.measurableSet q.compact.measure_lt_top.ne] at lt
    exact le.not_gt (sub_pos.mp lt)
  have h := closure_minimal inc p.compact.isClosed
  rw [q.convex.closure_interior_eq_closure_of_nonempty_interior qf,
    q.compact.isClosed.closure_eq] at h
  exact Subset.antisymm h sub

/-- At or above the cutoff, either there is a hollow quotient by a single
primitive direction or we have the unique maximal example at equality. -/
theorem sharp_projection {P : Set (Space (k+1))} (hk : 1 ≤ k) (p : LatticePolytope P)
    (full : (interior P).Nonempty) (hol : Disjoint (Diameter.Lattice (k+1)) (interior P))
    (big : (f 1 k : ℝ)^2 ≤ ((k+1).factorial : ℝ) * volume.real P) :
    (∃ h : Space (k+1) →ₗ[ℝ] Space k, h '' Diameter.Lattice (k+1) = Diameter.Lattice k ∧
      Disjoint (Diameter.Lattice k) (interior (h '' P))) ∨
    (MaximalPoly 1 P ∧ ((k+1).factorial : ℝ) * volume.real P = (f 1 k : ℝ)^2 ∧
      ∃ A : Space (k+1) ≃ᵃ[ℝ] Space (k+1), A '' Diameter.Lattice (k+1) = Diameter.Lattice (k+1) ∧
        A '' exampleBody 1 k = P) := by
  by_cases exc : Projects P
  · exact Or.inl exc
  have maxP : MaximalPoly 1 P := by
    refine ⟨p, full, fun z hz => by simpa using disjoint_left.mp hol hz, ?_⟩
    intro Q q avoid sub
    have miss : Disjoint (Diameter.Lattice (k+1)) (interior Q) :=
      disjoint_left.mpr fun z hz => by simpa using avoid z hz
    have le := exceptional_volume hk q (full.mono (interior_mono sub)) miss
      (fun proj => exc (proj.subset sub))
    exact eq_of_full_inclusion p q full sub
      ((mul_le_mul_iff_right₀ (show 0 < ((k+1).factorial : ℝ) by positivity)).mp
        (le.trans big))
  obtain ⟨le, eq⟩ := (averkov_conjecture_eight k).2.2 P maxP
  exact Or.inr ⟨maxP, le.antisymm big, eq (le.antisymm big)⟩

end Hollow
assert_kernel_only Hollow.Projects.subset
assert_kernel_only Hollow.maximal_not_projects
assert_kernel_only Hollow.mark_exists
assert_kernel_only Hollow.exceptional_last
assert_kernel_only Hollow.exceptional_volume
assert_kernel_only Hollow.eq_of_full_inclusion
assert_kernel_only Hollow.sharp_projection
#print axioms Hollow.sharp_projection
#check Hollow.sharp_projection
