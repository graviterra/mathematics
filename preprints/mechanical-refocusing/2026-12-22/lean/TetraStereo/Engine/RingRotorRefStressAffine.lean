import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStressForest

/-! # Automatic linearity from rectangle increments of a potential -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Filter Set Refocus
open scoped Topology InnerProductSpace

variable {X Y ι V Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
  {W : Submodule ℝ X} {g f : ι → Y → Y} {x : X}


namespace Incidence
variable (G : Incidence V J)

include G in
theorem additive (h0 : ∀ i, g i 0 = 0) (hm : ∀ y, assembled J g y ∈ W)
    (inj : ∀ i z, (J i).adjoint z ∈ W → z = 0) (i : ι) (s t : Y) :
    g i (s+t) = g i s + g i t := by
  classical
  obtain ⟨u,v,hu,hv,ho⟩ := G.simple i
  let x := G.move u s
  let y := G.move v (-t)
  have e := W.sub_mem (hm (x+y)) (W.add_mem (hm x) (hm y))
  unfold assembled at e
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · apply sub_eq_zero.mp
    apply inj i
    simpa only [map_add,map_sub,x,y,G.shift,hu,hv,one_smul,neg_one_smul,neg_neg] using e
  · intro j _ hj
    rcases ho j hj with p|p <;> simp [x,y,G.shift,p,h0]

omit [FiniteDimensional ℝ X] in
theorem work_symmetry {F : X → X} {U : X → ℝ} (hw : Work F U) (A : X → X)
    (he : ∀ x, A x = F x - F 0) (ha : ∀ x y, A (x+y) = A x + A y)
    (x y : X) : ⟪A x,y⟫_ℝ = ⟪A y,x⟫_ℝ := by
  have delta (u v : X) : U (u+v) - U v + ⟪A u,v⟫_ℝ = U u - U 0 := by
    let r (t : ℝ) := U (u+t • v) - U (t • v) + t * ⟪A u,v⟫_ℝ
    have hd (t : ℝ) : HasDerivAt r 0 t := by
      have d : HasDerivAt (fun t : ℝ => t • v) v t := by
        simpa using (hasDerivAt_id' t).smul_const v
      have H := (((hw _).comp_hasDerivAt t (d.const_add u)).sub
        ((hw _).comp_hasDerivAt t d)).add ((hasDerivAt_id' t).mul_const ⟪A u,v⟫_ℝ)
      have eq : F (u+t • v) = A u + F (t • v) := by
        have e := ha u (t • v)
        rw [he,he (t • v),← add_sub_assoc] at e
        exact sub_left_inj.mp e
      simp only [Function.comp_def,innerSL_apply_apply,inner_neg_left,eq,inner_add_left,one_mul] at H
      convert H using 1
      ring
    have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) 1 0
    simpa [r] using e
  have e := delta y x
  rw [add_comm y x] at e
  linarith only [e,delta x y]

include G in
theorem edge_symmetry (h0 : ∀ i, g i 0 = 0)
    (hs : ∀ x y, ⟪assembled J g x,y⟫_ℝ = ⟪assembled J g y,x⟫_ℝ)
    (i : ι) (s t : Y) : ⟪g i s,t⟫_ℝ = ⟪g i t,s⟫_ℝ := by
  classical
  obtain ⟨u,v,hu,hv,ho⟩ := G.simple i
  have e := hs (G.move u s) (G.move v (-t))
  simp only [assembled,sum_inner,ContinuousLinearMap.adjoint_inner_left,G.shift] at e
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · simpa [hu,hv] using e
  all_goals
    intro j _ hj
    rcases ho j hj with p|p <;> simp [p,h0]

theorem real_linear {u : Y → Y} (ha : ∀ s t, u (s+t) = u s + u t)
    (hs : ∀ s t, ⟪u s,t⟫_ℝ = ⟪u t,s⟫_ℝ) :
    ∃ A : Y →L[ℝ] Y, A.toLinearMap.IsSymmetric ∧ ∀ y, A y = u y := by
  have hm (c : ℝ) (x : Y) : u (c • x) = c • u x := by
    apply ext_inner_right ℝ
    intro y
    rw [hs,real_inner_smul_right,real_inner_smul_left,hs y x]
  let A : Y →ₗ[ℝ] Y := { toFun := u, map_add' := ha, map_smul' := hm }
  exact ⟨A.toContinuousLinearMap,fun x y => (hs x y).trans (real_inner_comm _ _),fun _ => rfl⟩


include G in
theorem affine {U Z : X → ℝ} (hu : Work (assembled J f) U) (hz : Work (assembled J g) Z)
    (h : ∀ y, assembled J f y - assembled J g y ∈ W)
    (inj : ∀ i z, (J i).adjoint z ∈ W → z = 0) :
    ∃ C : ι → Y →L[ℝ] Y, (∀ i, (C i).toLinearMap.IsSymmetric) ∧
      (∀ i y, f i y - g i y = C i y + (f i 0 - g i 0)) ∧
      ∀ x, assembled J (fun i => C i) x ∈ W := by
  let H (i : ι) (z : Y) := f i z - g i z - (f i 0 - g i 0)
  have h0 : ∀ i, H i 0 = 0 := fun i => sub_self _
  let F := assembled J f - assembled J g
  have eq (x : X) : assembled J H x = F x - F 0 := by
    simp only [H,F,Pi.sub_apply,assembled,map_zero,map_sub,Finset.sum_sub_distrib]
  have hm (x : X) : assembled J H x ∈ W := by
    rw [eq]; exact W.sub_mem (h _) (h _)
  have add := G.additive h0 hm inj
  have ha (x y : X) : assembled J H (x+y) = assembled J H x + assembled J H y := by
    simp only [assembled,map_add,add,Finset.sum_add_distrib]
  have sym := G.edge_symmetry h0 (work_symmetry (hu.minus hz) _ eq ha)
  choose C hc he using fun i => real_linear (add i) (sym i)
  refine ⟨C,hc,?_,?_⟩
  · intro i y
    rw [he]
    exact (sub_add_cancel _ _).symm
  · intro x
    simpa only [assembled,he] using hm x

assert_kernel_only affine
assert_kernel_only additive
assert_kernel_only work_symmetry
assert_kernel_only edge_symmetry
assert_kernel_only real_linear
end Incidence

theorem Bipartite.affine (G : Bipartite V J) (p : ι → Stretch) {t : ℝ} {T M : Set ℝ} {Z : X → ℝ}
    (ha : ∃ a, 0 < (p a).rest) (ht : t ∈ closure T) (hn : t ≠ 0) (hv : Work (assembled J g) Z)
    (he : observation (Stretch.force J p) T = observation (assembled J g) M) :
    ∃ C : ι → Y →L[ℝ] Y, (∀ i, (C i).toLinearMap.IsSymmetric) ∧
      (∀ i y, (p i).pull y - g i y = C i y + ((p i).pull 0 - g i 0)) ∧
      ∀ x, assembled J (fun i => C i) x ∈ quiet (Stretch.stiffness J p) (Stretch.test J p) (closure T) :=
  G.toIncidence.affine (Stretch.split J p).work hv ((Stretch.split J p).hidden hv he)
    (G.no_edge p ha ht hn)

assert_kernel_only Bipartite.affine
end TetraStereo.Engine.RingSaddle.Passage
end
