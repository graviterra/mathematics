import TetraStereo.Combinatorics.LeapClosedBase
import TetraStereo.Combinatorics.UniversalPatchCircle

/-!
# Coverage of the sphere by the closed search

A boundary row must fail somewhere on the set being cut. This excludes
zero normals on the sphere and dependent normals on a plane section.
When the whole section passes, the auxiliary plane samples it, including
the case where the section consists of a single point.
-/
namespace TetraStereo.Combinatorics.Gap
open HexagonStrip Universal
open scoped InnerProductSpace

private theorem helper_good (a : Axis) (n : a.vec ≠ 0) :
    a.helper.vec ≠ 0 ∧ ⟪a.vec,a.helper.vec⟫_ℝ = 0 := by
  constructor
  · intro h
    have z := congrArg (fun v : V => v 2) h
    by_cases hx : a.x = 0
    · have y := congrArg (fun v : V => v 1) h
      simp [Axis.helper,hx,Axis.vec,Matrix.cons_val_two] at y z
      apply n
      ext i
      fin_cases i <;> simp [Axis.vec,hx,y,z]
    simp [Axis.helper,hx,Axis.vec,Matrix.cons_val_two] at z
  by_cases hx : a.x = 0 <;>
    simp [Axis.helper,hx,Axis.vec,PiLp.inner_apply,Fin.sum_univ_succ] <;> ring

/-- Every feasible closed system either holds on the whole sphere or
has a feasible point on a pair of independent candidate planes. -/
theorem coverage (xs : List Plane) (e : ℝ) (h : ∃ m, Fits xs e m) :
    (∀ m : V, ‖m‖^2 = 1 → Fits xs e m) ∨
    ∃ p, Candidate xs p ∧ ∃ m, Fits xs e m ∧
      ⟪p.f.n.vec,m⟫_ℝ = p.f.height e ∧ ⟪p.j.n.vec,m⟫_ℝ = p.j.height e := by
  let L := xs.map (fun a => a.face e)
  by_cases all : ∀ m : V, ‖m‖^2 = 1 → Patch.Pass L m
  · exact Or.inl fun m u => (fits_face xs e m).mpr ⟨u,all m u⟩
  right
  push Not at all
  obtain ⟨m,hm⟩ := h
  obtain ⟨x,u,ok,r,hr,c,eq⟩ := Patch.boundary _ Patch.sphere_connected L
    ⟨m,(fits_face xs e m).mp hm⟩ all
  have n := Patch.cuts_nonzero c (ok r hr)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  let S := {y : V | ‖y‖^2 = 1 ∧ ⟪a.n.vec,y⟫_ℝ = a.height e}
  by_cases full : ∀ y ∈ S, Patch.Pass L y
  · obtain ⟨nz,orth⟩ := helper_good a.n n
    obtain ⟨y,v,f,g⟩ := Patch.circle_sample a.n.vec (a.height e) n x u eq a.helper.n.vec nz orth
    have ind : cp a.n.vec a.helper.n.vec ≠ 0 := fun k =>
      Hinge.normal_nonparallel nz (by rwa [real_inner_comm]) (Hinge.parallel_of_normal_zero n k)
    refine ⟨⟨a,a.helper⟩,⟨ha,Or.inr rfl,(Pair.det_pos _).mpr ind⟩,y,
      (fits_face xs e y).mpr ⟨v,full y ⟨v,f⟩⟩,f,?_⟩
    simpa [Plane.height,Plane.helper,Plane.offset] using g
  push Not at full
  obtain ⟨y,⟨v,f⟩,pass,s,hs,cut,g⟩ := Patch.boundary S
    (Patch.circle_connected _ _ n) L ⟨x,⟨u,eq⟩,ok⟩ full
  have ind := Patch.cuts_independent n cut f (pass s hs)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
  exact ⟨⟨a,b⟩,⟨ha,Or.inl hb,(Pair.det_pos _).mpr ind⟩,y,(fits_face xs e y).mpr ⟨v,pass⟩,f,g⟩

assert_kernel_only coverage
end TetraStereo.Combinatorics.Gap
