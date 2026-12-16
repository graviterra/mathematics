import TetraStereo.Combinatorics.UniversalPatchProgram

/-! # Finite mixtures of strict and closed carrier tests

Keep every positive closed margin fixed, including equalities attained
at the witness. For all other margins a common, sufficiently small
positive rational increment above the larger of zero and the prescribed
margin preserves that witness. Every strengthened answer is sound for
the original list. This gives a degree-eight witness and a positive
semidecision procedure, with no a priori bound on the required precision.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Strict
open HexagonStrip
open scoped InnerProductSpace

structure Input where
  frame : Pose.Erase.Frame
  axial : ℚ
  margin : ℚ
  strict : Bool

def Input.Holds (x : Input) (m : V) :=
  Pose.Relax.Accepts x.frame.a x.frame.r m x.axial x.margin x.strict

def Input.closed (x : Input) (ε : ℚ) : Reading :=
  ⟨x.frame,x.axial,if x.strict = false ∧ 0 < x.margin then x.margin else max 0 x.margin + ε⟩

def strengthen (xs : List Input) (ε : ℚ) : List Reading := xs.map (·.closed ε)

private theorem ray_pos {r m : V} (p : 0 < ⟪m,r⟫_ℝ) : 0 < ‖r‖^2 := by
  apply sq_pos_iff.mpr
  apply norm_ne_zero_iff.mpr
  intro e
  rw [e,inner_zero_right] at p
  exact lt_irrefl _ p

theorem Input.restore (x : Input) {ε : ℚ} (he : 0 < ε) {m : V}
    (fit : (x.closed ε).Holds m) : x.Holds m := by
  by_cases k : x.strict = false ∧ 0 < x.margin
  · simp only [closed,Reading.Holds,if_pos k] at fit
    rw [Holds,k.1]
    exact fit.2.2
  have inc : (x.margin : ℝ) < ((max 0 x.margin + ε : ℚ) : ℝ) := by
    exact_mod_cast lt_add_of_le_of_pos (le_max_right 0 x.margin) he
  simp only [closed,Reading.Holds,if_neg k,Pose.Relax.Accepts,Bool.false_eq_true,if_false] at fit
  obtain ⟨_,_,a,n,u,g⟩ := fit
  refine ⟨a,n,u,fun i => ⟨(g i).1,?_⟩⟩
  have strict := lt_of_lt_of_le (mul_lt_mul_of_pos_right inc (ray_pos (g i).1)) (g i).2
  split
  · exact strict
  exact strict.le

theorem Input.slack (x : Input) {m : V} (fit : x.Holds m) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ ε : ℚ, 0 < ε → ε ≤ δ → (x.closed ε).Holds m := by
  obtain ⟨a,n,u,g⟩ := fit
  have ax : 0 ≤ x.axial := by
    have nonneg := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans u)
      (sq_pos_iff.mpr (norm_ne_zero_iff.mpr a))
    exact_mod_cast nonneg
  by_cases k : x.strict = false ∧ 0 < x.margin
  · refine ⟨1,one_pos,fun ε _ _ => ?_⟩
    simp only [closed,Reading.Holds,if_pos k]
    rw [k.1] at g
    exact ⟨ax,k.2,a,n,u,g⟩
  let f (i : Fin 4) := ⟪m,x.frame.r i⟫_ℝ^2 / ‖x.frame.r i‖^2
  have gap (i) : ((max 0 x.margin : ℚ) : ℝ) < f i := by
    have p := ray_pos (g i).1
    have s := sq_pos_of_pos (g i).1
    rw [Rat.cast_max,Rat.cast_zero]
    refine max_lt (div_pos s p) ((lt_div_iff₀ p).mpr ?_)
    by_cases st : x.strict = false
    · have le : (x.margin : ℝ) ≤ 0 := by
        exact_mod_cast le_of_not_gt (fun t => k ⟨st,t⟩)
      exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg le p.le) s
    simpa only [if_pos (Bool.eq_true_of_not_eq_false st)] using (g i).2
  obtain ⟨j,_,low⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  obtain ⟨δ,hδ,d⟩ := exists_rat_btwn (sub_pos.mpr (gap j))
  refine ⟨δ,by exact_mod_cast hδ,fun ε he le => ?_⟩
  simp only [closed,Reading.Holds,if_neg k,Pose.Relax.Accepts,Bool.false_eq_true,if_false]
  refine ⟨ax,add_pos_of_nonneg_of_pos (le_max_left _ _) he,a,n,u,fun i => ⟨(g i).1,?_⟩⟩
  apply (le_div_iff₀ (ray_pos (g i).1)).mp
  rw [Rat.cast_add, add_comm]
  exact ((le_of_lt (lt_sub_iff_add_lt.mp (lt_of_le_of_lt (by exact_mod_cast le) d))).trans
    (low i (Finset.mem_univ i)))

theorem uniform (xs : List Input) (m : V) (n : ‖m‖^2 = 1) (ok : ∀ x ∈ xs, x.Holds m) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ ε : ℚ, 0 < ε → ε ≤ δ → Fits (strengthen xs ε) m := by
  induction xs with
  | nil => exact ⟨1,one_pos,fun _ _ _ => ⟨n,by simp [strengthen]⟩⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨d,hd,dx⟩ := x.slack ok.1
    obtain ⟨b,hb,bx⟩ := ih ok.2
    refine ⟨min d b,lt_min hd hb,fun ε he le => ⟨n,?_⟩⟩
    rw [le_min_iff] at le
    rw [strengthen,List.map_cons,List.forall_mem_cons]
    exact ⟨dx ε he le.1,(bx ε he le.2).2⟩

theorem sound (xs : List Input) {ε : ℚ} (he : 0 < ε) (z : Root)
    (e : (run (strengthen xs ε)).out = some z) :
    Well z ∧ ‖z.point‖^2 = 1 ∧ (∀ x ∈ xs, x.Holds z.point) ∧
    ∀ i, IsIntegral ℚ (z.point i) ∧ (minpoly ℚ (z.point i)).natDegree ≤ 8 := by
  obtain ⟨⟨n,all⟩,w,b⟩ := returns _ _ e
  exact ⟨w,n,fun x hx => x.restore he (all _ (List.mem_map_of_mem hx)),b⟩

theorem dyadic (xs : List Input) (yes : ∃ m : V, ‖m‖^2 = 1 ∧ ∀ x ∈ xs, x.Holds m) :
    ∃ N : ℕ, ∀ k ≥ N, ∃ z : Root, (run (strengthen xs ((1/2)^k))).out = some z := by
  obtain ⟨m,n,ok⟩ := yes
  obtain ⟨δ,hδ,fit⟩ := uniform xs m n ok
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/2 : ℚ) < 1)
  refine ⟨N,fun k hk => ?_⟩
  have le := (pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1/2) (by norm_num) hk).trans hN.le
  cases e : (run (strengthen xs ((1/2)^k))).out with
  | none => exact ((rejects _).mp e ⟨m,fit _ (by positivity) le⟩).elim
  | some z => exact ⟨z,rfl⟩

theorem witness (xs : List Input) (yes : ∃ m : V, ‖m‖^2 = 1 ∧ ∀ x ∈ xs, x.Holds m) :
    ∃ z : Root, Well z ∧ ‖z.point‖^2 = 1 ∧ (∀ x ∈ xs, x.Holds z.point) ∧
    ∀ i, IsIntegral ℚ (z.point i) ∧ (minpoly ℚ (z.point i)).natDegree ≤ 8 := by
  obtain ⟨N,ok⟩ := dyadic xs yes
  obtain ⟨z,e⟩ := ok N le_rfl
  exact ⟨z,sound xs (by positivity) z e⟩

assert_kernel_only Input.restore
assert_kernel_only Input.slack
assert_kernel_only uniform
assert_kernel_only sound
assert_kernel_only dyadic
assert_kernel_only witness
end TetraStereo.Combinatorics.Universal.Patch.Strict
