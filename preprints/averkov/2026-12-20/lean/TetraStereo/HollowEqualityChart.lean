import TetraStereo.HollowAverkovBound
import TetraStereo.HollowContactEquality

/-! A necessary geometric form for every equality case. The last
coordinate is a segment over a simplex with an interior lattice mark.
The conclusion records both the lattice chart and the fibre endpoints. -/
open Set MeasureTheory
namespace Hollow
open Diameter Marked

theorem equality_chart {k : ℕ} {P : Set (Space (k+1))}
    (kp : 1 ≤ k) (p : Simplex.MaximalPoly 1 P)
    (big : (f 1 k:ℝ)^2 ≤ ((k+1).factorial:ℝ)*volume.real P) :
    ∃ b ∈ Diameter.Lattice (k+1), ∃ e : Space (k+1) ≃ₗ[ℝ] (Space k × Space 1),
      e '' Lattice (k+1) = Lattice k ×ˢ Lattice 1 ∧
      ∃ K : Set (Space k × Space 1), K = e '' move P b ∧
      Disjoint (Lattice k ×ˢ Lattice 1) (interior K) ∧
      (0:Space k) ∈ interior (base K) ∧
      (k.factorial:ℝ)*volume.real (base K) = (f 1 k:ℝ) ∧
      ∃ y ∈ Lattice k, ∃ v : Fin k → Space k, (∀ i, v i ∈ Lattice k) ∧
        base K = convexHull ℝ (insert y (range v)) ∧
        |(edgeMatrix (Fin.cons (0:Space k) v)).det| = 1 ∧
        (edgeMatrix (Fin.cons y v)).det ≠ 0 ∧
        ∃ l u : Space k →ᵃ[ℝ] ℝ, ∃ z : ℤ, l 0 = z ∧ u 0 = (z:ℝ)+1 ∧
          ∀ x ∈ base K, fibre K x = {t | t 0 ∈ Icc (l x) (u x)} ∧ mass K x = u x-l x := by
  have r : HasRank P k := last_rank (by omega) p big
  obtain ⟨_,_,g,onto,a,el⟩ := r
  obtain ⟨b,hb,hg⟩ := show a ∈ g '' Lattice (k+1) by rw [onto]; exact el.1
  obtain ⟨e,he,grid,vol⟩ := split_projection g onto
  let Q := move P b
  let K := e '' Q
  have pq := move_poly p.1 hb
  have hi : e '' interior Q = interior K := e.toContinuousLinearEquiv.toHomeomorph.image_interior Q
  have ff : (interior K).Nonempty := by
    rw [← hi]
    have fq : (interior Q).Nonempty := by unfold Q; rw [move_interior]; exact p.2.1.image _
    exact fq.image _
  have hh : Disjoint (Lattice k ×ˢ Lattice 1) (interior K) := by
    rw [← hi,← grid,disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp (move_hollow p hb) hx (e.injective eq ▸ hy)
  have be : base K = g '' Q := by simp only [K,base,image_image,he]
  have ee : Eligible (base K) 0 := by rw [be,show Q = move P b from rfl,move_image,hg]; exact el.zero
  have pp : Simplex.LatticePolytope (base K) := by rw [be]; exact lattice_image pq g onto
  have bb : volume.real K = volume.real P := by
    change (volume (e '' Q)).toReal = _
    rw [vol]
    exact move_vol P b
  refine ⟨b,hb,e,grid,K,rfl,hh,ee.2.1,?_⟩
  exact terminal_simplex (pq.compact.image e.toContinuousLinearEquiv.continuous)
    (pq.convex.linear_image e.toLinearMap) ff hh kp pp ee.2.1 ee.2.2 (by rwa [bb])

end Hollow
assert_kernel_only Hollow.equality_chart
#print axioms Hollow.equality_chart
