import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessRead

/-! # A fourth-rank certificate for every equal-mass clique -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Chart

theorem star_free {h t : ℝ} {c : ι → ℝ} (hd : d ∉ T) (ht : B.same (insert d T) t)
    (tn : t ≠ 0) (e : Chart.diag h ≠ rest h)
    (ne : Chart.diag h - rest h + (T.card:ℝ)*rest h ≠ 0)
    (eq : ∀ i ∈ T, ∑ j ∈ B.edges (insert d T), c j * B.square (axis T d h) i j *
      (B.square (axis T d h) i j - t^2) = 0) :
    ∀ j ∈ B.fresh T d, c j = 0 := by
  have z (i : Ω) (hi : i ∈ T) :
      ∑ a ∈ T, B.lift T d c a * (if i = a then Chart.diag h else rest h) = 0 := by
    rw [B.lift_sum]
    apply (mul_eq_zero.mp (show
      (∑ j ∈ B.fresh T d, c j * (if i = B.neighbor d j then Chart.diag h else rest h)) * t^4 = 0
      from ?_)).resolve_right (pow_ne_zero _ tn)
    rw [Finset.sum_mul]
    have g := eq i hi
    rw [B.decompose,Finset.sum_eq_zero (s := B.edges T) (fun j hj => by
      rw [square,B.edge_axis hd ht hj]
      split <;> ring),add_zero] at g
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) g
    rw [square,B.star_axis ht hd hi hj]
    unfold Chart.diag rest
    split <;> ring
  intro j hj
  rw [← B.lift_at hj c]
  exact Chart.solve e ne z _ (B.corner hj).1

theorem other_free {h t : ℝ} {c : ι → ℝ} (hd : d ∉ T) (ht : B.same (insert d T) t)
    (tn : t ≠ 0) (z : ∀ j ∈ B.fresh T d, c j = 0)
    (eq : ∀ i ∈ T, ∀ k ∈ T, ∑ j ∈ B.edges (insert d T),
      c j * B.square (axis T d h) i j * B.square (axis T d h) k j = 0) :
    ∀ j ∈ B.edges T, c j = 0 := by
  intro j hj
  obtain ⟨l,r⟩ := B.mem_edges.mp hj
  have e := eq _ l _ r
  rw [B.decompose,Finset.sum_eq_zero (s := B.fresh T d)
    (fun k hk => by rw [z k hk,zero_mul,zero_mul]),zero_add,
    Finset.sum_eq_single_of_mem j hj] at e
  · rw [square,square,B.edge_axis hd ht hj,B.edge_axis hd ht hj,
      if_pos (Or.inl rfl),if_pos (Or.inr rfl)] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero _ tn))).resolve_right
      (pow_ne_zero _ tn)
  intro k hk ne
  rw [square,square,B.edge_axis hd ht hk,B.edge_axis hd ht hk]
  rcases B.only j k ne with hl|hr
  · have ep := not_or.mp (mt B.ends.mpr (not_not.mpr hl))
    simp [Ne.symm ep.1,Ne.symm ep.2]
  have ep := not_or.mp (mt B.ends.mpr (not_not.mpr hr))
  simp [Ne.symm ep.1,Ne.symm ep.2]

theorem equal_clique {t : ℝ} (hd : d ∉ T) (cl : B.Clique (insert d T))
    (ht : B.same (insert d T) t) : Often fun w => B.Pairs (insert d T) w := by
  obtain ⟨h,eh,ee,ne⟩ := Chart.exists_chart T.card
  let u (i : Ω) := ((Fintype.equivFin Ω i).val:ℝ)+1
  have inj : Function.Injective u := by
    intro i j h
    apply (Fintype.equivFin Ω).injective
    apply Fin.ext
    unfold u at h
    exact_mod_cast add_right_cancel h
  have nz : ∀ i, u i ≠ 0 := by intro i; unfold u; positivity
  have tn : t ≠ 0 := (ht d (Finset.mem_insert_self _ _)) ▸ (B.pos d).ne'
  obtain ⟨w,mat⟩ := B.system_exists (h := h) hd cl ht u
  apply B.often_pairs (w := w)
  intro c eq
  have orth := fun i hi j hj => axis_orth (a := i) (b := j) hd hi hj eh
  obtain ⟨e,f⟩ := B.extract ht tn orth inj nz mat eq
  have z := B.star_free hd ht tn ee ne e
  intro j hj
  by_cases old : j ∈ B.edges T
  · exact B.other_free hd ht tn z f j old
  exact z j (Finset.mem_sdiff.mpr ⟨hj,old⟩)

assert_kernel_only star_free
assert_kernel_only other_free
assert_kernel_only equal_clique
end TetraStereo.Engine.RingSaddle.Passage.Network
end
