import TetraStereo.HollowAffine
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Integral changes of coordinates, including non-saturated images. -/
noncomputable section
namespace Hollow.Simplex
open Set MeasureTheory
variable {d n u : ℕ} {A : Vec d →ₗ[ℝ] Vec d}

theorem lattice_lift_det (lat : MapsTo A (lattice d) (lattice d))
    {z : Vec d} (hz : z ∈ lattice d) :
    ∃ v ∈ lattice d, A v = (LinearMap.det A) • z := by
  have h (j : Fin d) : ∃ v : Fin d → ℤ, (fun i => (v i : ℝ)) = A (Pi.single j 1) := by
    apply lat
    simpa only [show (basis j : Vec d) = Pi.single j 1 by
      ext i; simp [basis,Pi.single_apply,eq_comm]] using basis_mem j
  choose w hw using h
  let M : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => w j i
  have mat : M.map (fun t => (t : ℝ)) = LinearMap.toMatrix' A := by
    ext i j
    exact congrFun (hw j) i
  have ev (x : Fin d → ℤ) : A (fun i => (x i : ℝ)) =
      fun i => ((M.mulVec x i : ℤ) : ℝ) := by
    rw [← LinearMap.toMatrix'_mulVec,← mat]
    ext i
    simp [Matrix.mulVec,dotProduct]
  obtain ⟨t,rfl⟩ := hz
  refine ⟨_,⟨M.adjugate.mulVec t,rfl⟩,?_⟩
  rw [ev,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,
    Matrix.one_mulVec,← LinearMap.det_toMatrix',← mat,← Int.cast_det]
  ext i
  simp

theorem onto_of_unit_det (lat : MapsTo A (lattice d) (lattice d))
    (hd : |LinearMap.det A| = 1) : A '' lattice d = lattice d := by
  refine Subset.antisymm lat.image_subset ?_
  intro z hz
  obtain ⟨v,hv,eq⟩ := lattice_lift_det lat hz
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with pos | neg
  · exact ⟨v,hv,by simpa [pos] using eq⟩
  · have h0 : (0 : Vec d) ∈ lattice d := ⟨0,by ext; simp⟩
    exact ⟨0-v,lattice_sub h0 hv,by rw [map_sub,map_zero,eq,neg];simp⟩

theorem LatticePolytope.moved {P : Set (Vec (n+1))} (h : LatticePolytope P)
    {T : Vec (n+1) →ₗ[ℝ] Vec (n+1)} (lat : MapsTo T (lattice _) (lattice _))
    {c : Vec (n+1)} (hc : c ∈ lattice _) :
    LatticePolytope (Simplex.moved T c P) := by
  obtain ⟨S,hs,zs,rfl⟩ := h
  let F := AffineMap.mk' (fun x => c + T x) T 0 (by simp [add_comm])
  refine ⟨F '' S,hs.image _,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact lattice_add hc (lat (zs hx))
  rw [← F.image_convexHull,Simplex.moved,image_image]
  rfl

variable {T : Vec (n+1) →ₗ[ℝ] Vec (n+1)} {z : Vec (n+1)} {P : Set (Vec (n+1))}

theorem MaximalPoly.moved_shadow (h : MaximalPoly u P)
    (lat : MapsTo T (lattice _) (lattice _)) (hz : z ∈ lattice _)
    (hu : 0 < u) (det : LinearMap.det T ≠ 0)
    (nn : ∀ x ∈ moved T ((u : ℝ) • z) P, ∀ i, 0 ≤ x i) :
    Shadow u (moved T ((u : ℝ) • z) P) := by
  have cul : (u : ℝ) • z ∈ lattice _ := by
    obtain ⟨w,rfl⟩ := hz
    exact ⟨fun i => u * w i,by ext; simp⟩
  apply shadow_of_grid (h.1.moved lat cul) hu nn
  let π := (drop n).comp T
  have onto : Function.Surjective π := by
    obtain ⟨σ,hr,_⟩ := split_lattice (drop n) (drop_onto n)
    intro y
    obtain ⟨x,hx⟩ := (T.equivOfDetNeZero det).surjective (σ y)
    exact ⟨x,congrArg (drop n) (show T x = σ y from hx) |>.trans (hr y)⟩
  obtain ⟨v,hv,eq⟩ := lattice_lift_det lat (basis_mem 0)
  have nz : v ≠ 0 := by
    intro e
    have f := congrFun eq 0
    simp [e,basis] at f
    exact det f.symm
  have hk : π v = 0 := by
    change drop n (T v) = 0
    rw [eq,map_smul,show drop n (basis 0) = 0 by ext i; simp [drop,basis,eq_comm],smul_zero]
  obtain ⟨x,hx,inside⟩ := h.project_image π onto hv hk nz
  let c := (u : ℝ) • z
  have id : drop n '' moved T c P = (Homeomorph.addLeft (drop n c)) '' (π '' P) := by
    simp only [moved,image_image,map_add,π,LinearMap.comp_apply]
    rfl
  have lz : drop n (z + T x) ∈ lattice n :=
    drop_onto n ▸ mem_image_of_mem (drop n) (lattice_add hz (lat hx))
  refine ⟨_,lz,?_⟩
  rw [id,← Homeomorph.image_interior, map_add,smul_add]
  exact ⟨_,inside,by simp [c,π]⟩

/-- Sharp volume and lattice rigidity for a maximal body with a specified
integer affine enclosure. Neither maximality in the new coordinates nor
surjectivity on the target lattice is assumed. -/
theorem MaximalPoly.integral_enclosure {L : Vec (n+1)} {b : ℕ → ℝ}
    (h : MaximalPoly u P) (lat : MapsTo T (lattice _) (lattice _)) (hz : z ∈ lattice _)
    (e : Frame u L b) (sub : moved T ((u : ℝ) • z) P ⊆ region L 1)
    {s p m N : ℕ} (hm : 0 < m) (hp : m ≤ p) (hn : 0 < N) (hs : N < s+p+m)
    (det : |LinearMap.det T| = m)
    (tail : Bary.tail b n = 1 - (s : ℝ) / N) (last : (u : ℝ) / L 0 = (p : ℝ) / N) :
    (n+1).factorial * (volume P).toReal ≤ ((f u n : ℝ)^2 / u) ∧
    ((n+1).factorial * (volume P).toReal = ((f u n : ℝ)^2 / u) →
      |LinearMap.det T| = 1 ∧ T '' lattice _ = lattice _ ∧
        moved T ((u : ℝ) • z) P = exampleBody u n) := by
  have nz : LinearMap.det T ≠ 0 := abs_pos.mp (det.symm ▸ (by exact_mod_cast hm : 0 < (m : ℝ)))
  have sol := h.moved_shadow lat hz e.grid nz (fun _ hx => (sub hx).1)
  obtain ⟨lim,eq⟩ := e.minor_bound T _ P sol sub hm hp hn hs det tail last
  exact ⟨lim,fun w => ⟨(eq w).1,onto_of_unit_det lat (eq w).1,(eq w).2⟩⟩

end Hollow.Simplex
assert_kernel_only Hollow.Simplex.lattice_lift_det
assert_kernel_only Hollow.Simplex.onto_of_unit_det
assert_kernel_only Hollow.Simplex.LatticePolytope.moved
assert_kernel_only Hollow.Simplex.MaximalPoly.moved_shadow
assert_kernel_only Hollow.Simplex.MaximalPoly.integral_enclosure
#print axioms Hollow.Simplex.MaximalPoly.integral_enclosure
