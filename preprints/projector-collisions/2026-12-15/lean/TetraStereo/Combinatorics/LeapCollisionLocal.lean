import TetraStereo.Combinatorics.LeapCollisionPair

namespace TetraStereo.Combinatorics.Universal.Collision
open Filter Topology
open scoped InnerProductSpace
noncomputable section

/-! Local point separation and local two-sided stability agree. To
handle the unit constraints, append the squared lengths only when
applying the ambient derivative estimate. -/

namespace Reading

variable {I : Type} [Fintype I] {d : ℕ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (M : Reading I d Y) {p : Pose I d}

def Regular (p : Pose I d) :=
  ∀ v, Tangent p v → fderiv ℝ M.observe p v = 0 → v = 0

def Separates (p : Pose I d) :=
  ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, Units x → Units y → M.observe x = M.observe y → x = y

def Stable (p : Pose I d) :=
  ∃ U ∈ 𝓝 p, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ x ∈ U, ∀ y ∈ U, Units x → Units y →
      ‖M.observe x - M.observe y‖ ≤ A * ‖x-y‖ ∧
      ‖x-y‖ ≤ B * ‖M.observe x - M.observe y‖

theorem separates_regular (hp : Units p) (h : M.Separates p) : M.Regular p := by
  obtain ⟨U,hU,hi⟩ := h
  intro v ht hz
  by_contra ne
  obtain ⟨t,h₁,h₂,u₁,u₂,e,_,ee⟩ := (M.collision hp ht ne hz hU).exists
  exact e (hi _ h₁ _ h₂ u₁ u₂ ee)

theorem joint_inj (h : M.Regular p) : Function.Injective (fderiv ℝ M.joint p) := by
  let L := (fderiv ℝ M.joint p).toLinearMap
  have hL : LinearMap.ker L = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change fderiv ℝ M.joint p v = 0 at hv
    rw [M.joint_derivative] at hv
    apply h v _ (congrArg Prod.fst hv)
    intro i
    have e : 2*⟪p i,v i⟫_ℝ = 0 := congrFun (congrArg Prod.snd hv) i
    exact (mul_eq_zero.mp e).resolve_left two_ne_zero
  exact LinearMap.ker_eq_bot.mp hL

theorem joint_gap {x y : Pose I d} (hx : Units x) (hy : Units y) :
    ‖M.joint x - M.joint y‖ = ‖M.observe x - M.observe y‖ := by
  have e : lengths x = lengths y := by
    funext i
    rw [lengths,lengths,hx i,hy i]
  simp only [joint,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,e,sub_self,norm_zero,
    max_eq_left (norm_nonneg _)]

theorem regular_stable (h : M.Regular p) : M.Stable p := by
  have hs : HasStrictFDerivAt M.joint (fderiv ℝ M.joint p) p :=
    M.joint_smooth.hasStrictFDerivAt one_ne_zero
  obtain ⟨_,_,hL⟩ :=
    (fderiv ℝ M.joint p).toLinearMap.injective_iff_antilipschitz.mp (M.joint_inj h)
  have e := hs.isTheta_sub (hL.isInducing (fderiv ℝ M.joint p).continuous)
  obtain ⟨A,ha,hu⟩ := e.isBigO.exists_pos
  obtain ⟨B,hb,hl⟩ := e.isBigO_symm.exists_pos
  obtain ⟨U,hU,hp,he⟩ := exists_nhds_square (hu.bound.and hl.bound)
  refine ⟨U,hU.mem_nhds hp,A,B,ha,hb,fun x hx y hy ux uy => ?_⟩
  rw [← M.joint_gap ux uy]
  exact he (Set.mk_mem_prod hx hy)

theorem stable_separates (h : M.Stable p) : M.Separates p := by
  obtain ⟨U,hU,_,_,_,_,he⟩ := h
  refine ⟨U,hU,fun x hx y hy ux uy e => ?_⟩
  have hxy := (he x hx y hy ux uy).2
  rw [e,sub_self,norm_zero,mul_zero] at hxy
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hxy)

theorem local_iff (hp : Units p) :
    (M.Separates p ↔ M.Regular p) ∧ (M.Regular p ↔ M.Stable p) := by
  exact ⟨⟨M.separates_regular hp,fun h => M.stable_separates (M.regular_stable h)⟩,
    ⟨M.regular_stable,fun h => M.separates_regular hp (M.stable_separates h)⟩⟩

end Reading
assert_kernel_only Reading.local_iff
assert_kernel_only Reading.regular_stable

end
end TetraStereo.Combinatorics.Universal.Collision
