import TetraStereo.Combinatorics.LeapClosedBase

/-! # Equivalence of the coordinate records and both polar tests -/
namespace TetraStereo.Combinatorics.Gap
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def embed (x : Point) : V := !₂[x.1,x.2.1,x.2.2]

def coordinates (v : V) : Point := (v 0,v 1,v 2)

theorem embed_coordinates (v : V) : embed (coordinates v) = v := by
  ext i
  fin_cases i <;> rfl

theorem norm_embed (x : Point) : ‖embed x‖^2 = x.1^2 + x.2.1^2 + x.2.2^2 := by
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_succ]
  norm_num [embed,Matrix.cons_val_two]
  ring

theorem inner_embed (a : Plane) (x : Point) : ⟪a.n.vec,embed x⟫_ℝ = a.projection x := by
  norm_num [PiLp.inner_apply,Fin.sum_univ_succ,embed,Axis.vec,Plane.projection,Matrix.cons_val_two]
  ring

theorem tight_iff_fits (xs : List Plane) (e : ℝ) (x : Point) :
    Tight xs e x ↔ Fits xs e (embed x) := by
  simp only [Tight,Fits,Unit,Plane.Tight,Plane.height,norm_embed,inner_embed]

theorem exists_fits (xs : List Plane) (e : ℝ) :
    (∃ x, Tight xs e x) ↔ ∃ m, Fits xs e m := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨embed x,(tight_iff_fits xs e x).mp hx⟩
  · rintro ⟨m,hm⟩
    exact ⟨coordinates m,(tight_iff_fits xs e _).mpr (by rwa [embed_coordinates])⟩

def poleVec (s : Bool) : V := embed (0,0,side s)

theorem pole_unit (s : Bool) : ‖poleVec s‖^2 = 1 := by
  cases s <;> norm_num [poleVec,norm_embed,side]

theorem pole_pass (xs : List Plane) (e : ℝ) (s : Bool) :
    Fits xs e (poleVec s) ↔ ∀ a ∈ xs, 0 ≤ a.pole s e := by
  rw [Fits,and_iff_right (pole_unit s)]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  rw [poleVec,inner_embed]
  simp only [Plane.projection,Plane.height,Plane.pole,Int.cast_mul,Int.cast_neg]
  constructor <;> intro h <;> linarith

assert_kernel_only embed_coordinates
assert_kernel_only tight_iff_fits
assert_kernel_only exists_fits
assert_kernel_only pole_pass
end
end TetraStereo.Combinatorics.Gap
