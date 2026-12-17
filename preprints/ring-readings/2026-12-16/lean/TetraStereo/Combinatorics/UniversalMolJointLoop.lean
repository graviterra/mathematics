import TetraStereo.KernelOnly
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

/-!
# Winding parity without choosing an argument

A loop is even when it has a continuous, closed square root. On two
nearby nonvanishing loops the pointwise quotient lies in the open ball
of radius one about one. Its principal square root transfers a closed
lift. Compactness supplies one step size for the whole homotopy.

A half-period sign change forces the square root to have opposite
endpoints. Only the displacement from the origin is used. The paths
need neither derivatives nor a distinguished basepoint.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Loop
open Set

def Even (g : ℝ → ℂ) :=
  ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 2) ∧ u 0 = u 2 ∧ ∀ t ∈ Icc (0:ℝ) 2, u t ^ 2 = g t

theorem constant (z : ℂ) : Even (fun _ => z) := by
  obtain ⟨a,e⟩ := Complex.isSquare z
  exact ⟨fun _ => a,continuousOn_const,rfl,fun _ _ => (sq a).trans e.symm⟩

theorem nearby (g f : ℝ → ℂ) (cg : ContinuousOn g (Icc 0 2)) (cf : ContinuousOn f (Icc 0 2))
    (ge : g 0 = g 2) (fe : f 0 = f 2) (nz : ∀ t ∈ Icc (0:ℝ) 2, g t ≠ 0)
    (near : ∀ t ∈ Icc (0:ℝ) 2, dist (f t) (g t) < ‖g t‖) (h : Even g) : Even f := by
  obtain ⟨u,cu,ends,root⟩ := h
  have slit (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) : f t / g t ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball,dist_eq_norm,div_sub_one (nz t ht),norm_div,
      div_lt_one (norm_pos_iff.mpr (nz t ht)),← dist_eq_norm]
    exact near t ht
  refine ⟨fun t => u t * (f t / g t) ^ (((2:ℕ):ℂ)⁻¹),
    cu.mul ((cf.div cg nz).cpow continuousOn_const slit),?_,?_⟩
  · simp only [ends,ge,fe]
  intro t ht
  rw [mul_pow,root t ht,Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0)]
  exact mul_div_cancel₀ _ (nz t ht)

private theorem steps (P : ℝ → Prop) (h : P 0) {δ : ℝ} (pos : 0 < δ)
    (move : ∀ s ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, dist r s < δ → P s → P r) : P 1 := by
  have reach (n : ℕ) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (le : r ≤ (n:ℝ)*(δ/2)) : P r := by
    induction n generalizing r with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at le
      rwa [le.antisymm hr.1]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at le
      by_cases small : r ≤ δ/2
      · exact move 0 ⟨le_rfl,zero_le_one⟩ r hr
          (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1]; linarith) h
      have mem : r-δ/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith only [hr.2,pos]⟩
      exact move _ mem r hr (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
        (ih _ mem (by linarith))
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(δ/2))
  exact reach n 1 ⟨zero_le_one,le_rfl⟩ ((div_lt_iff₀ (half_pos pos)).mp hn).le

theorem homotopy (H : ℝ → ℝ → ℂ)
    (cont : ContinuousOn (Function.uncurry H) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 2))
    (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 2, H s t ≠ 0)
    (ends : ∀ s ∈ Icc (0:ℝ) 1, H s 0 = H s 2) (h : Even (H 0)) : Even (H 1) := by
  have c : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨a,b⟩,mem,least⟩ := c.exists_isMinOn ⟨(0,0),by simp⟩ cont.norm
  have pos := norm_pos_iff.mpr (nz a mem.1 b mem.2)
  obtain ⟨δ,δpos,close⟩ :=
    Metric.uniformContinuousOn_iff.mp (c.uniformContinuousOn_of_continuous cont) _ pos
  refine steps (fun s => Even (H s)) h δpos ?_
  intro s hs r hr d lift
  refine nearby _ _ (cont.uncurry_left s hs) (cont.uncurry_left r hr)
    (ends s hs) (ends r hr) (nz s hs) ?_ lift
  intro t ht
  have ds : dist (r,t) (s,t) < δ := by simp [Prod.dist_eq,d]
  exact (close _ ⟨hr,ht⟩ _ ⟨hs,ht⟩ ds).trans_le (least (show (s,t) ∈ _ from ⟨hs,ht⟩))

theorem odd (g : ℝ → ℂ) (nz : ∀ t ∈ Icc (0:ℝ) 2, g t ≠ 0)
    (anti : ∀ t ∈ Icc (0:ℝ) 1, g (t+1) = -g t) : ¬ Even g := by
  rintro ⟨u,cu,ends,root⟩
  let v (t : ℝ) := u (t+1) / u t
  have small : Icc (0:ℝ) 1 ⊆ Icc (0:ℝ) 2 :=
    Icc_subset_Icc le_rfl (by norm_num)
  have shift : MapsTo (fun t : ℝ => t+1) (Icc 0 1) (Icc 0 2) := by
    intro t ht
    exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have unz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t ≠ 0 := by
    intro z
    exact nz t (small ht) (by rw [← root _ (small ht),z]; norm_num)
  have cv : ContinuousOn v (Icc 0 1) :=
    (cu.comp (continuousOn_id.add continuousOn_const) shift).div (cu.mono small) unz
  have sign (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : v t = Complex.I ∨ v t = -Complex.I := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    unfold v
    rw [div_pow,root _ (shift ht),root _ (small ht),anti _ ht,neg_div,
      div_self (nz t (small ht)),Complex.I_sq]
  have fin : (v '' Icc 0 1).Finite := by
    refine ((finite_singleton (-Complex.I)).insert Complex.I).subset ?_
    rintro _ ⟨t,ht,rfl⟩
    exact sign t ht
  have e : v 0 = v 1 := by
    by_contra ne
    exact (isPreconnected_Icc.image v cv).infinite_of_nontrivial
      ⟨v 0,⟨0,by simp,rfl⟩,v 1,⟨1,by simp,rfl⟩,ne⟩ fin
  have eq : u 1 / u 0 = u 0 / u 1 := by simpa [v,← ends,one_add_one_eq_two] using e
  have z := (div_eq_div_iff (unz 0 (by simp)) (unz 1 (by simp))).mp eq
  rw [← sq,← sq,root _ (by norm_num : (1:ℝ) ∈ Icc 0 2),root _ (by simp)] at z
  have a : g 1 = -g 0 := by simpa using anti 0 (by simp)
  apply nz 0 (by simp)
  exact (mul_eq_zero.mp (show (2:ℂ)*g 0 = 0 by rw [two_mul]; exact (neg_eq_iff_add_eq_zero.mp (a.symm.trans z)))).resolve_left two_ne_zero

assert_kernel_only constant
assert_kernel_only nearby
assert_kernel_only homotopy
assert_kernel_only odd
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Loop
