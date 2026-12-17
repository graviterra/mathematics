import TetraStereo.Combinatorics.UniversalMolSpatialPencil
import TetraStereo.Combinatorics.UniversalMolSpatialAxisFrame

/-! # An unrestricted scalar and a bit cover the full axis stabilizer

Reflection in a plane containing the axis sends the image of b back to b.
The remaining transformation fixes two independent vectors, so can only
fix or negate the remaining normal. This includes rotations through a
half-turn and the case where b was already fixed. The assumed map need
only preserve inner products. No linearity witness or inverse is required.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open HexagonStrip
open scoped InnerProductSpace

variable {d a b : V}

/-- A registration between equal-length displacements, including equality. -/
theorem refl_exchange {x y : V} (same : ⟪x,x⟫_ℝ = ⟪y,y⟫_ℝ) :
    refl (x-y) x = y := by
  exact refl_send x y (by simpa only [real_inner_self_eq_norm_sq] using same)

private theorem fixed {n x : V} (h : ⟪x,n⟫_ℝ = 0) : refl n x = x := by
  simp [refl,(real_inner_comm x n).trans h]

private theorem on_normal (ha : a ≠ 0) : refl a a = -a := by
  rw [refl,mul_div_cancel_right₀ _ (real_inner_self_pos.mpr ha).ne',two_smul]
  abel

private theorem fixed_frame (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (da : ⟪d,a⟫_ℝ = 0) (db : ⟪d,b⟫_ℝ = 0) (ab : ⟪a,b⟫_ℝ = 0)
    (G : V → V) (iso : ∀ x y, ⟪G x,G y⟫_ℝ = ⟪x,y⟫_ℝ)
    (fd : G d = d) (fa : G a = a) (fb : G b = b) (x : V) : G x = x := by
  apply axis_ext hd ha hb da db ab
  · simpa only [fd] using iso d x
  · simpa only [fa] using iso a x
  · simpa only [fb] using iso b x

private theorem fixed_pair (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (da : ⟪d,a⟫_ℝ = 0) (db : ⟪d,b⟫_ℝ = 0) (ab : ⟪a,b⟫_ℝ = 0)
    (G : V → V) (iso : ∀ x y, ⟪G x,G y⟫_ℝ = ⟪x,y⟫_ℝ)
    (fd : G d = d) (fb : G b = b) :
    ∃ bit : Bool, ∀ x, G x = if bit then refl a x else x := by
  have ba := (real_inner_comm a b).trans ab
  have dg : ⟪d,G a⟫_ℝ = 0 := by simpa only [fd] using (iso d a).trans da
  have bg : ⟪b,G a⟫_ℝ = 0 := by simpa only [fb] using (iso b a).trans ba
  obtain ⟨u,v,eq⟩ := axis_perp hd ha hb da db ab dg
  rw [eq,inner_add_right,real_inner_smul_right,real_inner_smul_right,ba,mul_zero,zero_add] at bg
  have zv := (mul_eq_zero.mp bg).resolve_right (real_inner_self_pos.mpr hb).ne'
  rw [zv,zero_smul,add_zero] at eq
  have norm := iso a a
  rw [eq,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two] at norm
  have one : u^2 = 1 := mul_right_cancel₀ (real_inner_self_pos.mpr ha).ne'
    (norm.trans (one_mul _).symm)
  rcases sq_eq_one_iff.mp one with pos|neg
  · rw [pos,one_smul] at eq
    exact ⟨false,fixed_frame hd ha hb da db ab G iso fd eq fb⟩
  rw [neg,neg_one_smul,← on_normal ha] at eq
  have undo := fixed_frame hd ha hb da db ab (fun x => refl a (G x))
    (fun x y => (refl_inner a _ _).trans (iso x y))
    (by simp only [fd,fixed da]) (by simp only [eq,refl_refl]) (by simp only [fb,fixed ba])
  refine ⟨true,fun x => ?_⟩
  exact (refl_refl a (G x)).symm.trans (congrArg (refl a) (undo x))

theorem axis_complete (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (da : ⟪d,a⟫_ℝ = 0) (db : ⟪d,b⟫_ℝ = 0) (ab : ⟪a,b⟫_ℝ = 0)
    (F : V → V) (iso : ∀ x y, ⟪F x,F y⟫_ℝ = ⟪x,y⟫_ℝ) (fix : F d = d) :
    ∃ t : ℝ, ∃ bit : Bool, ∀ x, F x = refl (pencil a b t) (if bit then refl a x else x) := by
  have choose : ∃ n : V, n ≠ 0 ∧ ⟪d,n⟫_ℝ = 0 ∧ refl n (F b) = b := by
    by_cases eq : F b = b
    · exact ⟨a,ha,da,by rw [eq,fixed ((real_inner_comm a b).trans ab)]⟩
    refine ⟨F b-b,sub_ne_zero.mpr eq,?_,refl_exchange (iso b b)⟩
    have h : ⟪d,F b⟫_ℝ = ⟪d,b⟫_ℝ := by simpa only [fix] using iso d b
    rw [inner_sub_right,h,sub_self]
  obtain ⟨n,ne,dn,nb⟩ := choose
  obtain ⟨bit,h⟩ := fixed_pair hd ha hb da db ab (fun x => refl n (F x))
    (fun x y => (refl_inner n _ _).trans (iso x y)) (by simp only [fix,fixed dn]) nb
  obtain ⟨u,v,eq⟩ := axis_perp hd ha hb da db ab dn
  have nz : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! z
    simp [z.1,z.2] at eq
    exact ne eq
  obtain ⟨t,r,hr,et⟩ := pencil_onto a b u v nz
  refine ⟨t,bit,fun x => ?_⟩
  rw [et,← eq,refl_scale n _ r hr,← h x,refl_refl]

assert_kernel_only refl_exchange
assert_kernel_only axis_complete
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
