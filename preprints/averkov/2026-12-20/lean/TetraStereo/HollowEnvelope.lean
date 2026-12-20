import TetraStereo.HollowCut
import Mathlib.Analysis.SpecificLimits.Basic

/-! Sharp bound for maximal lattice polytopes contained in a real
coordinate simplex of reciprocal sum 1/u. No section inequalities, flatness
estimates, or hypotheses on the vertices of P beyond maximality are used. -/
noncomputable section
namespace Hollow.Simplex
open Set Finset MeasureTheory Filter Topology
variable {n u : ℕ} {L : Vec (n+1)} {b : ℕ → ℝ}

structure Frame (u : ℕ) (L : Vec (n+1)) (b : ℕ → ℝ) : Prop where
  grid : 0 < u
  pos : ∀ i, 0 < L i
  order : ∀ i, i + 1 < n → b (i+1) ≤ b i
  last : ∀ i : Fin n, L i.succ ≤ L 0
  ratio : ∀ i : Fin n, b i = (u : ℝ) / L i.succ

structure Envelope (u : ℕ) (L : Vec (n+1)) (b : ℕ → ℝ) : Prop extends Frame u L b where
  unit : ∑ i, (u : ℝ) / L i = 1

variable {P : Set (Vec (n+1))}

theorem Envelope.residual_eq (e : Envelope u L b) :
    Bary.tail b n = (u : ℝ) / L 0 := by
  have h := e.unit
  rw [Fin.sum_univ_succ] at h
  unfold Bary.tail
  rw [← Fin.sum_univ_eq_sum_range b]
  simp_rw [e.ratio]
  linarith

theorem Frame.product_eq (e : Frame u L b) :
    Bary.prod u b n *
    ((u : ℝ)/L 0) = (u : ℝ) / ∏ i, L i := by
  rw [Fin.prod_univ_succ]
  unfold Bary.prod
  rw [← Fin.prod_univ_eq_prod_range (fun i => b i/u)]
  have he (i : Fin n) : b i / u = (L i.succ)⁻¹ := by
    have hp : (0 : ℝ) < u := by exact_mod_cast e.grid
    rw [e.ratio]
    have hl := e.pos i.succ
    field_simp
  simp_rw [he]
  rw [prod_inv_distrib]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem Frame.tail_pos (e : Frame u L b) (hx : Shadow u P) (sub : P ⊆ region L 1) :
    ∑ i ∈ range n, b i < 1 := by
  obtain ⟨x,hx,inc⟩ := hx.2
  rw [← Fin.sum_univ_eq_sum_range b]
  by_cases hn : n = 0
  · subst n; simp
  have cap := (sub hx).2
  rw [gauge,Fin.sum_univ_succ] at cap
  have h : ∑ i : Fin n, b i < ∑ i : Fin n, x i.succ / L i.succ := by
    have hlt (i : Fin n) : b i < x i.succ / L i.succ := by
      rw [e.ratio i]
      exact div_lt_div_of_pos_right (inc i) (e.pos _)
    let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
    exact sum_lt_sum (fun j _ => (hlt j).le) ⟨i,mem_univ _,hlt i⟩
  linarith only [h,cap,div_nonneg ((sub hx).1 0) (e.pos 0).le]

theorem Frame.admissible (e : Frame u L b) (hx : Shadow u P)
    (sub : P ⊆ region L 1) : Bary.Admissible u b n := by
  have hu : (0 : ℝ) < u := by exact_mod_cast e.grid
  have bp (i : ℕ) (hi : i < n) : 0 < b i := by
    rw [show b i = _ from e.ratio ⟨i,hi⟩]
    exact div_pos hu (e.pos _)
  let a := fun (N i : ℕ) => ⌊b i * N⌋₊
  let g := fun (N i : ℕ) => (a N i : ℝ) / N
  have conv (i : ℕ) (hi : i < n) : Tendsto (fun N => g N i) atTop (𝓝 (b i)) :=
    (tendsto_nat_floor_mul_div_atTop (bp i hi).le).comp tendsto_natCast_atTop_atTop
  have hsum (k : ℕ) (hk : k ≤ n) :
      Tendsto (fun N => ∑ i ∈ range k, g N i) atTop (𝓝 (∑ i ∈ range k, b i)) :=
    tendsto_finset_sum _ fun i hi => conv i (lt_of_lt_of_le (mem_range.mp hi) hk)
  have ht : ∑ i ∈ range n, b i < 1 :=
    e.tail_pos hx sub
  have ap : ∀ᶠ N in atTop, ∀ i ∈ range n, 0 < g N i :=
    (eventually_all_finset _).mpr fun i hi =>
      (conv i (mem_range.mp hi)).eventually (lt_mem_nhds (bp i (mem_range.mp hi)))
  have good : ∀ᶠ N in atTop, Bary.Admissible u (g N) n := by
    filter_upwards [ap, eventually_gt_atTop (0 : ℕ),
      (hsum n le_rfl).eventually (gt_mem_nhds ht)] with N hpos hN hlt
    have pn : (0 : ℝ) < N := by exact_mod_cast hN
    have pos : ∀ i < n, 0 < a N i := by
      intro i hi
      have q := hpos i (mem_range.mpr hi)
      by_contra! bad
      simp [g,Nat.eq_zero_of_le_zero bad] at q
    have scale (i : Fin n) : (a N i : ℝ) * L i.succ ≤ (u : ℝ) * N := by
      have low : (a N i : ℝ) ≤ b i * N := Nat.floor_le (mul_nonneg (bp i i.isLt).le pn.le)
      rw [e.ratio i] at low
      have lp := e.pos i.succ
      apply le_trans (mul_le_mul_of_nonneg_right low lp.le)
      field_simp
      exact le_rfl
    have inner : InnerWeight u L (a N) N := ⟨e.grid,e.pos,hN,pos,scale⟩
    have total : 1 + ∑ i ∈ range n, a N i ≤ N := by
      change ∑ i ∈ range n, (a N i : ℝ) / N < 1 at hlt
      rw [← Finset.sum_div,div_lt_iff₀ pn,one_mul] at hlt
      have hs : ∑ i ∈ range n, a N i < N := by exact_mod_cast hlt
      omega
    exact Box.admissible e.grid pos (fun i hi =>
      Nat.floor_mono (mul_le_mul_of_nonneg_right (e.order i hi) pn.le))
      total (inner.unique hx sub)
  refine ⟨e.grid,bp,e.order,?_⟩
  intro k hk
  have hp : Tendsto (fun N => Bary.prod u (g N) k) atTop (𝓝 (Bary.prod u b k)) :=
    tendsto_finset_prod _ fun i hi => (conv i (lt_of_lt_of_le (mem_range.mp hi) hk)).div_const _
  exact le_of_tendsto_of_tendsto hp (tendsto_const_nhds.sub (hsum k hk))
    (good.mono fun _ h => h.budget k hk)


theorem Envelope.intercepts (e : Envelope u L b) (hx : MaximalPoly u P)
    (sub : P ⊆ region L 1) :
    (∏ i, L i) ≤ (f u n : ℝ)^2 / u ∧
    ((∏ i, L i) = (f u n : ℝ)^2 / u → L = axes u n) := by
  have hu : (0 : ℝ) < u := by exact_mod_cast e.grid
  have ad := e.toFrame.admissible (hx.shadow e.grid fun x h => (sub h).1) sub
  have last : n = 0 ∨ Bary.tail b n ≤ b (n-1) := by
    by_cases h : n = 0
    · exact Or.inl h
    right
    let i : Fin n := ⟨n-1,by omega⟩
    change Bary.tail b n ≤ b i
    rw [e.residual_eq,e.ratio i]
    exact div_le_div_of_nonneg_left hu.le (e.pos _) (e.last i)
  obtain ⟨bound,pin⟩ := Bary.full_product ad last
  have fp : (0 : ℝ) < f u n := by exact_mod_cast f_positive e.grid n
  have pp : 0 < ∏ i, L i := Finset.prod_pos fun i _ => e.pos i
  have iden : Bary.prod u b n * Bary.tail b n = (u : ℝ) / ∏ i, L i := by
    rw [e.residual_eq,e.toFrame.product_eq]
  rw [iden] at bound
  unfold Bary.residual at bound
  constructor
  · field_simp at bound ⊢
    linarith
  intro eq
  have mass : Bary.residual u n ^ 2 = Bary.prod u b n * Bary.tail b n := by
    rw [iden,eq]
    unfold Bary.residual
    field_simp
  obtain ⟨tail,entries⟩ := pin mass
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Bary.tail b n = (u : ℝ)/f u n at tail
    rw [e.residual_eq] at tail
    simp only [axes, Fin.cons_zero]
    exact mul_left_cancel₀ hu.ne' ((div_eq_div_iff (e.pos 0).ne' fp.ne').mp tail).symm
  · have hh := entries j j.isLt
    change b j = (u : ℝ)/((f u j : ℝ)+1) at hh
    rw [e.ratio j] at hh
    simp only [axes,Fin.cons_succ,Shear.L,Nat.cast_add,Nat.cast_one]
    exact mul_left_cancel₀ hu.ne' ((div_eq_div_iff (e.pos j.succ).ne' (by positivity)).mp hh).symm

theorem Envelope.sharp (e : Envelope u L b) (hx : MaximalPoly u P)
    (sub : P ⊆ region L 1) :
    (n+1).factorial * (volume P).toReal ≤ (f u n : ℝ)^2 / u ∧
    ((n+1).factorial * (volume P).toReal = (f u n : ℝ)^2 / u ↔
      P = exampleBody u n) := by
  obtain ⟨lim,rigid⟩ := e.intercepts hx sub
  have hv := volume_region _ e.pos 1 zero_le_one
  rw [one_pow,one_mul] at hv
  have pn : 0 < ((n+1).factorial : ℝ) := by positivity
  have mid : (n+1).factorial * (volume P).toReal ≤ ∏ i, L i := by
    have hm := measure_mono (μ := volume) sub
    rw [hv] at hm
    have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (div_nonneg (Finset.prod_nonneg (fun i _ => (e.pos i).le))
        pn.le)] at hs
    rwa [mul_comm,← le_div_iff₀ pn]
  refine ⟨mid.trans lim,fun eq => ?_, fun eq => ?_⟩
  · have hl := rigid (le_antisymm lim (eq.ge.trans mid))
    have ex := (attainment e.grid n).1
    exact (hx.2.2.2 _ ex.1 ex.2.2.1 (by rw [hl] at sub; exact sub)).symm
  · rw [eq,(attainment e.grid n).2.2,ENNReal.toReal_ofReal (by positivity)]
    exact mul_div_cancel₀ _ pn.ne'

end Hollow.Simplex
assert_kernel_only Hollow.Simplex.Envelope.intercepts
assert_kernel_only Hollow.Simplex.Envelope.sharp
#print axioms Hollow.Simplex.Envelope.sharp
