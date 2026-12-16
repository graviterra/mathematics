import TetraStereo.Combinatorics.UniversalPatchReading

/-! # A cyclic triple that forces a single spherical normal

Each axis reappears with reversed sign as the next carrier in the cycle.
The two inequalities therefore force equality in the squared projection.
The carrier sign distinguishes the two possible square roots.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Frame
open HexagonStrip Pose.Relax
open scoped InnerProductSpace
noncomputable section

def a : V := !₂[1,1,0]
def b : V := !₂[1,-1,3]
def c : V := !₂[3,-3,-2]

def Matches (x : V) : Prop :=
  Accepts a (fun _ => -b) x (1/3) (1/3) false ∧
  Accepts b (fun _ => -c) x (1/3) (1/3) false ∧
  Accepts c (fun _ => -a) x (1/3) (1/3) false

def normal : V :=
  -((1 / Real.sqrt 6) • a + (1 / Real.sqrt 33) • b + (1 / Real.sqrt 66) • c)

private def Signed (v x : V) : Prop :=
  ⟪v,x⟫_ℝ < 0 ∧ ⟪v,x⟫_ℝ^2 = 1/3 * ‖v‖^2

private theorem pin {u v w x : V}
    (h : Accepts v (fun _ => -w) x (1/3) (1/3) false)
    (g : Accepts u (fun _ => -v) x (1/3) (1/3) false) : Signed v x := by
  have y := g.2.2.2 0
  rw [inner_neg_right,real_inner_comm,neg_pos,norm_neg,neg_sq] at y
  exact ⟨y.1,le_antisymm h.2.2.1 y.2⟩

private theorem read {v w x : V} (h : Signed v x) (g : Signed w x) (hx : ‖x‖^2 = 1) :
    Accepts v (fun _ => -w) x (1/3) (1/3) false := by
  refine ⟨?_,hx,h.2.le,fun _ => ?_⟩
  · intro e
    have q := h.1
    rw [e,inner_zero_left] at q
    exact lt_irrefl _ q
  rw [inner_neg_right,real_inner_comm,neg_pos,norm_neg,neg_sq]
  exact ⟨g.1,g.2.ge⟩

private theorem projections :
    ⟪a,normal⟫_ℝ = -(2 / Real.sqrt 6) ∧
    ⟪b,normal⟫_ℝ = -(11 / Real.sqrt 33) ∧
    ⟪c,normal⟫_ℝ = -(22 / Real.sqrt 66) := by
  simp only [normal,inner_neg_right,inner_add_right,real_inner_smul_right]
  simp only [a,b,c,PiLp.inner_apply,Fin.sum_univ_succ]
  norm_num [Matrix.cons_val_two]
  exact ⟨by ring,by ring,by ring⟩

private theorem unit_normal : ‖normal‖^2 = 1 := by
  have h (x : V) : ⟪normal,x⟫_ℝ =
      -((1 / Real.sqrt 6) * ⟪a,x⟫_ℝ + (1 / Real.sqrt 33) * ⟪b,x⟫_ℝ +
        (1 / Real.sqrt 66) * ⟪c,x⟫_ℝ) := by
    simp only [normal,inner_neg_left,inner_add_left,real_inner_smul_left]
  rw [← real_inner_self_eq_norm_sq,h,projections.1,projections.2.1,projections.2.2]
  simp only [mul_neg,div_mul_div_comm,← sq]
  norm_num [Real.sq_sqrt]

theorem normal_matches : Matches normal := by
  have lens : ‖a‖^2 = 2 ∧ ‖b‖^2 = 11 ∧ ‖c‖^2 = 22 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    simp only [a,b,c,PiLp.inner_apply,Fin.sum_univ_succ]
    norm_num [Matrix.cons_val_two]
  have p : Signed a normal ∧ Signed b normal ∧ Signed c normal := by
    simp only [Signed,projections.1,projections.2.1,projections.2.2,lens.1,lens.2.1,lens.2.2,
      neg_sq,div_pow]
    norm_num [Real.sq_sqrt]
  exact ⟨read p.1 p.2.1 unit_normal,read p.2.1 p.2.2 unit_normal,read p.2.2 p.1 unit_normal⟩

private theorem same {v x y : V} (h : Signed v x) (g : Signed v y) :
    ⟪v,x⟫_ℝ = ⟪v,y⟫_ℝ := by
  apply neg_injective
  rw [← sq_eq_sq₀ (neg_nonneg.mpr h.1.le) (neg_nonneg.mpr g.1.le),neg_sq,neg_sq,h.2,g.2]

theorem matches_iff (x : V) : Matches x ↔ x = normal := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ normal_matches⟩
  obtain ⟨u,v,w⟩ := normal_matches
  have ha := same (pin h.1 h.2.2) (pin u w)
  have hb := same (pin h.2.1 h.1) (pin v u)
  have hc := same (pin h.2.2 h.2.1) (pin w v)
  have orth : ⟪normal,x - normal⟫_ℝ = 0 := by
    have e (z : V) (hz : ⟪z,x⟫_ℝ = ⟪z,normal⟫_ℝ) : ⟪z,x - normal⟫_ℝ = 0 := by
      rw [inner_sub_right,hz,sub_self]
    conv_lhs => lhs; unfold normal
    simp only [inner_neg_left,inner_add_left,real_inner_smul_left,e a ha,e b hb,e c hc,
      mul_zero,add_zero,neg_zero]
  rw [inner_sub_right,real_inner_self_eq_norm_sq,unit_normal,real_inner_comm] at orth
  apply sub_eq_zero.mp
  rw [← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,h.1.2.1,unit_normal]
  linarith only [orth]

theorem coordinate {x : V} (h : Matches x) :
    x 0 = -(1 / Real.sqrt 6 + 1 / Real.sqrt 33 + 3 / Real.sqrt 66) := by
  rw [(matches_iff x).mp h]
  simp [normal,a,b,c]
  ring

/-- Scales may differ across all four carriers. Reversing the axis also
preserves acceptance because only its squared projection is constrained. -/
theorem rescale {a m : V} {r : Fin 4 → V} {u t k : ℝ} {d : Fin 4 → ℝ}
    (hk : k ≠ 0) (hd : ∀ i, 0 < d i) :
    Accepts (k • a) (fun i => d i • r i) m u t false ↔ Accepts a r m u t false := by
  have ax : ⟪k • a,m⟫_ℝ^2 ≤ u * ‖k • a‖^2 ↔ ⟪a,m⟫_ℝ^2 ≤ u * ‖a‖^2 := by
    rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,
      mul_left_comm u,mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hk)]
  have ray (i : Fin 4) : t * ‖d i • r i‖^2 ≤ ⟪m,d i • r i⟫_ℝ^2 ↔
      t * ‖r i‖^2 ≤ ⟪m,r i⟫_ℝ^2 := by
    rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,
      mul_left_comm t,mul_le_mul_iff_right₀ (sq_pos_of_pos (hd i))]
  simp only [Accepts,Bool.false_eq_true,if_false,ax,ray]
  simp [hk,real_inner_smul_right,mul_pos_iff_of_pos_left (hd _)]

assert_kernel_only normal_matches
assert_kernel_only matches_iff
assert_kernel_only coordinate
assert_kernel_only rescale
end
end TetraStereo.Combinatorics.Universal.Patch.Frame
