import TetraStereo.Combinatorics.LeapGateExtend

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! A multiplication of two existing affine wires uses precisely two
new trienes. Centering makes the lift of zero independent of the circuit. -/

variable {n k : ℕ} {f g : Wire k}

private theorem rational_scale (hf : Aff k f) (hg : Aff k g) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ ∀ p, Valid p →
      |(q : ℝ) * f (obs p)| ≤ 1/8 ∧ |(q : ℝ) * g (obs p)| ≤ 1/8 := by
  obtain ⟨A,ha⟩ := hf.bound
  obtain ⟨B,hb⟩ := hg.bound
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (max (8*A) (8*B)))
  have h₀ : (0:ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have h₁ := lt_of_le_of_lt (le_max_right _ _) hm
  have h₂ := lt_of_le_of_lt (le_max_left _ _) h₁
  have h₃ := lt_of_le_of_lt (le_max_right _ _) h₁
  refine ⟨(m : ℚ)⁻¹,by push_cast; positivity,fun p hp => ?_⟩
  push_cast
  rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr h₀),inv_mul_le_iff₀ h₀,inv_mul_le_iff₀ h₀]
  constructor <;> linarith [ha p hp,hb p hp]

private theorem polar (x y : ℝ) (A B q : ℚ) (hq : 0 < (q:ℝ)) :
    (((4*q^2)⁻¹ : ℚ) : ℝ) *
       (((q:ℝ)*((x-A)+(y-B)))^2 - ((q:ℝ)*((x-A)-(y-B)))^2) +
      (A:ℝ)*y + (B:ℝ)*x - ((A*B : ℚ) : ℝ) = x*y := by
  push_cast
  field_simp
  ring

theorem product_pair (hf : Aff k f) (hg : Aff k g) :
    ∃ w : Fin 2 → Wire k, Layout.Drives w ∧ ∃ v : Wire (k+2), Aff (k+2) v ∧
      ∀ {n : ℕ} (D : Layout n k) (x : Vec n),
        v (obs ((D.extend w).encode x)) = f (obs (D.encode x)) * g (obs (D.encode x)) := by
  obtain ⟨A,hA⟩ := hf.rational
  obtain ⟨B,hB⟩ := hg.rational
  have af := hf.sub (.const A)
  have ag := hg.sub (.const B)
  obtain ⟨q,hq,hb⟩ := rational_scale (af.add ag) (af.sub ag)
  let w : Fin 2 → Wire k :=
    ![fun z => (q:ℝ)*((f z-A)+(g z-B)),fun z => (q:ℝ)*((f z-A)-(g z-B))]
  have hw : Layout.Drives w := by
    constructor
    · intro i
      fin_cases i
      · exact (af.add ag).scale q
      · exact (af.sub ag).scale q
    · intro i
      fin_cases i <;> simp [w,hA,hB]
    · intro p hp i
      fin_cases i
      · exact (hb p hp).1
      · exact (hb p hp).2
  let v : Wire (k+2) := fun z =>
    (((4*q^2)⁻¹ : ℚ) : ℝ)*(S (z (headIx k 0))-S (z (headIx k 1))) +
       (A:ℝ)*g (drop z) + (B:ℝ)*f (drop z) - ((A*B : ℚ) : ℝ)
  have hv : Aff (k+2) v := by
    have d := ((Aff.s (headIx k 0)).sub (.s (headIx k 1))).scale ((4*q^2)⁻¹)
    exact ((d.add (hg.drop.scale A)).add (hf.drop.scale B)).sub (.const (A*B))
  refine ⟨w,hw,v,hv,fun D x => ?_⟩
  simp only [v,obs_apply,Layout.encode_head,chart_S,← obs_drop,Layout.encode_tail]
  exact polar _ _ A B q hq

assert_kernel_only product_pair

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
