import TetraStereo.Combinatorics.EmptySimplexContraction
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform forbidden neighbourhood of positive barycentric coordinates

A finite annihilator vector near the target must have positive integer
representatives summing to exactly p. This contradicts hollowness.
-/
namespace Zakharov.PhaseLift

open Finset EmptySimplexPacking

variable {ι : Type*} [Fintype ι] [Nontrivial ι] {p : ℕ}

/-- Realizing multiplicities by a length-p list requires no primality assumption. -/
theorem multiplicity {G : Type*} [AddCommMonoid G] {X : ι → G}
    (hh : Hollow p X) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (tot : ∑ i, m i = p) (hz : ∑ i, m i • X i = 0) : False := by
  classical
  have hc : Fintype.card (Fin p) = Fintype.card (Σ i, Fin (m i)) := by
    simp [Fintype.card_sigma,tot]
  let e := Fintype.equivOfCardEq hc
  have ha : ∑ k : Fin p, X (e k).1 = 0 := by
    calc
      _ = ∑ y : (Σ i, Fin (m i)), X y.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by simpa [Fintype.sum_sigma] using hz
  obtain ⟨i,j,ne⟩ := exists_pair_ne ι
  apply ne
  simpa using hh (fun k => (e k).1) ha
    (e.symm ⟨i,⟨0,hm i⟩⟩) (e.symm ⟨j,⟨0,hm j⟩⟩)

theorem mass [NeZero p] {a : ι → ZMod p} (ha : ∑ i, a i = 0)
    (pos : ∀ i, 0 < (a i).val)
    (ht : ∑ i, ((a i).val : ℝ) / p < 2) : ∑ i, (a i).val = p := by
  have hp : 0 < p := NeZero.pos p
  have d : p ∣ ∑ i, (a i).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa using ha
  have lo : 0 < ∑ i, (a i).val := sum_pos (fun i _ => pos i) univ_nonempty
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at ht
  rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at ht
  have hi : ∑ i, (a i).val < 2 * p := by exact_mod_cast ht
  obtain ⟨k,hk⟩ := d
  have kpos : 0 < k := by by_contra! h; rw [show k = 0 by omega,mul_zero] at hk; omega
  have klt : k < 2 := Nat.lt_of_mul_lt_mul_left (a := p) (by rw [← hk,mul_comm]; omega)
  rw [hk, show k = 1 by omega, mul_one]

/-- No p-dependent choice of error tolerance is needed. -/
theorem avoids {θ : ι → ℝ} (pos : ∀ i, 0 < θ i) (total : ∑ i, θ i = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {p d : ℕ} [NeZero p] {X : ι → Fin d → ZMod p},
      Hollow p X → ∀ a : ι → ZMod p, (∑ i, a i) = 0 →
        (∀ j, ∑ i, a i * X i j = 0) → ¬ ∀ i, |((a i).val : ℝ) / p - θ i| < ε := by
  obtain ⟨k,_,hk⟩ := exists_min_image univ θ univ_nonempty
  refine ⟨θ k,pos k,?_⟩
  intro p d hp X hh a ha zero near
  have both (i : ι) := abs_lt.mp (lt_of_lt_of_le (near i) (hk i (mem_univ _)))
  have am (i : ι) : 0 < (a i).val := by
    have h : 0 < ((a i).val : ℝ) / p := by linarith [(both i).1]
    by_contra! h0
    simp [show (a i).val = 0 by omega] at h
  have hi : ∑ i, ((a i).val : ℝ) / p < 2 := by
    calc
      _ < ∑ i, 2 * θ i := sum_lt_sum_of_nonempty univ_nonempty
        (fun i _ => by linarith [(both i).2])
      _ = _ := by rw [← mul_sum,total,mul_one]
  apply multiplicity hh _ am (mass ha am hi)
  ext j
  simp only [sum_apply, Pi.smul_apply, Pi.zero_apply]
  simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]
  exact zero j

private theorem no_alias {u t : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 < t) (ht' : t < 1)
    (h : Complex.exp (2 * Real.pi * Complex.I * u) =
      Complex.exp (2 * Real.pi * Complex.I * t)) : u = t := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have nz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have he : u = t + k := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ nz
    rw [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, hk]
    ring
  obtain ⟨lo,hi⟩ := hu
  have k1 : -1 < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
  have k2 : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  simpa [show k = 0 by omega] using he

private theorem phase_radius {t ε : ℝ} (ht : 0 < t) (ht' : t < 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
      ‖Complex.exp (2 * Real.pi * Complex.I * x) /
        Complex.exp (2 * Real.pi * Complex.I * t) - 1‖ < δ → |x-t| < ε := by
  let s := Set.Icc (0:ℝ) 1 ∩ {x : ℝ | ε ≤ |x-t|}
  have hs : IsCompact s := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  let f : ℝ → ℝ := fun x => ‖Complex.exp (2 * Real.pi * Complex.I * x) /
    Complex.exp (2 * Real.pi * Complex.I * t) - 1‖
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hpos : ∀ x ∈ s, 0 < f x := by
    intro x hx
    apply norm_pos_iff.mpr
    intro hz
    have eq := (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp (sub_eq_zero.mp hz)
    have xt := no_alias hx.1 ht ht' eq
    have hxt : ε ≤ |x-t| := hx.2
    rw [xt, sub_self, abs_zero] at hxt
    exact (not_lt_of_ge hxt) he
  obtain ⟨δ,hδ,bound⟩ := hs.exists_forall_le' hf.continuousOn hpos
  refine ⟨δ,hδ,fun x hx near => ?_⟩
  exact lt_of_not_ge (fun bad => (not_lt_of_ge (bound x ⟨hx,bad⟩)) near)

/-- Uniform exclusion expressed directly in complex phases. -/
theorem avoids_phase {θ : ι → ℝ} (pos : ∀ i, 0 < θ i) (total : ∑ i, θ i = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {p d : ℕ} [NeZero p] {X : ι → Fin d → ZMod p},
      Hollow p X → ∀ a : ι → ZMod p, (∑ i, a i) = 0 →
        (∀ j, ∑ i, a i * X i j = 0) → ¬ ∀ i,
          ‖Complex.exp (2 * Real.pi * Complex.I * ((a i).val : ℂ) / (p:ℂ)) /
            Complex.exp (2 * Real.pi * Complex.I * (θ i : ℂ)) - 1‖ < δ := by
  classical
  have hi (i : ι) : θ i < 1 := by
    obtain ⟨j,hj⟩ := exists_ne i
    calc
      θ i = ∑ k, if k = i then θ k else 0 := by simp
      _ < ∑ k, θ k := sum_lt_sum
        (fun k _ => by split; exact le_rfl; exact (pos k).le)
        ⟨j,mem_univ _,by simpa [hj] using pos j⟩
      _ = 1 := total
  obtain ⟨ε,he,avoid⟩ := avoids pos total
  choose δ hδ hnear using fun i => phase_radius (pos i) (hi i) he
  obtain ⟨j,_,hj⟩ := exists_min_image univ δ univ_nonempty
  refine ⟨δ j,hδ j,?_⟩
  intro p d hp X hh a ha zero near
  apply avoid hh a ha zero
  intro i
  have hp' : 0 < p := NeZero.pos _
  apply hnear i
  · refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (ZMod.val_lt (a i)).le
  · rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, ← mul_div_assoc]
    exact (near i).trans_le (hj i (mem_univ _))

section Relations
omit [Nontrivial ι]
variable {d : ℕ} (X : ι → Fin d → ZMod p)

/-- Linear relations on the columns and the constant row. -/
def H : AddSubgroup (ι → ZMod p) where
  carrier := {a | (∑ i, a i) = 0 ∧ ∀ j, ∑ i, a i * X i j = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,k⟩
    exact ⟨by simp [sum_add_distrib,ha,hb],
      fun j => by simp [add_mul,sum_add_distrib,h,k]⟩
  neg_mem' := by
    rintro a ⟨ha,h⟩
    exact ⟨by simp [sum_neg_distrib,ha], fun j => by simp [sum_neg_distrib,h]⟩

theorem H_const (g : H X) : ∑ i, g.val i = 0 := g.property.1
theorem H_coord (g : H X) (j : Fin d) : ∑ i, g.val i * X i j = 0 := g.property.2 j

variable [NeZero p]

noncomputable def phase (g : H X) (i : ι) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((g.val i).val : ℂ) / (p:ℂ))

theorem phase_add (g t : H X) (i : ι) :
    phase X (g + t) i = phase X g i * phase X t i := by
  unfold phase
  rw [← Complex.exp_add]
  symm
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  let u := g.val i
  let v := t.val i
  let n := (u.val + v.val) / p
  refine ⟨(n : ℤ),?_⟩
  have e : ((u+v).val:ℂ) + (p:ℂ)*n = (u.val:ℂ) + v.val := by
    rw [ZMod.val_add]
    exact_mod_cast Nat.mod_add_div (u.val + v.val) p
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  change (2 * Real.pi * Complex.I * (u.val : ℂ) / (p:ℂ)) +
    (2 * Real.pi * Complex.I * (v.val : ℂ) / (p:ℂ)) =
    (2 * Real.pi * Complex.I * ((u+v).val : ℂ) / (p:ℂ)) + _ * _
  rw [Int.cast_natCast, ← add_div, ← mul_add, ← e]
  field_simp

omit [NeZero p] in
theorem phase_norm (g : H X) (i : ι) : ‖phase X g i‖ = 1 := by
  unfold phase
  have e := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (g.val i).val / p)
  push_cast at e
  convert e using 3
  ring

/-- The integral characters trivial on a finite relation are precisely the
ones whose coefficient row pairs to zero with it modulo p. -/
theorem phase_relation (r : ι → ℤ) (g : H X) :
    (∏ i, phase X g i ^ r i) = 1 ↔ (∑ i, (r i : ZMod p) * g.val i) = 0 := by
  let v := ∑ i, r i * ((g.val i).val : ℤ)
  let T := (2 * Real.pi * Complex.I : ℂ)
  have nz : T ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have eval : (∏ i, phase X g i ^ r i) = Complex.exp (((v:ℂ) * T) / p) := by
    simp only [phase, ← Complex.exp_int_mul, ← Complex.exp_sum]
    congr 1
    simp only [v,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_mul,div_eq_mul_inv]
    apply sum_congr rfl
    intro i _
    unfold T
    ring
  have residue : (v : ZMod p) = ∑ i, (r i : ZMod p) * g.val i := by
    simp only [v,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [eval, ← residue, ZMod.intCast_zmod_eq_zero_iff_dvd, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,hn⟩
    have hv : (v:ℂ) = (p:ℂ) * n := by
      apply mul_right_cancel₀ nz
      rw [(div_eq_iff hp).mp hn]
      unfold T
      ring
    exact ⟨n,by exact_mod_cast hv⟩
  · rintro ⟨n,hn⟩
    refine ⟨n, (div_eq_iff hp).mpr ?_⟩
    rw [hn,Int.cast_mul,Int.cast_natCast]
    unfold T
    ring

assert_kernel_only phase_relation
assert_kernel_only H_const
assert_kernel_only H_coord
assert_kernel_only phase_add
assert_kernel_only phase_norm
end Relations

assert_kernel_only avoids_phase
assert_kernel_only multiplicity
assert_kernel_only mass
assert_kernel_only avoids

end Zakharov.PhaseLift
