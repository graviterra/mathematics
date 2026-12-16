import TetraStereo.Combinatorics.MomentFive

/-! # Localization at the labels with no mixed zero sum

The one-slot contraction has the same value everywhere. If a quartic
relation uses any protected label, the two-slot contraction gives a
nonsingular diagonal on all protected labels.
-/
namespace Zakharov.Lattice
open EmptySimplex.Contraction EmptySimplexPacking Finset
variable {ι : Type} {p n : ℕ} {v : ι → Space p 5}

def Safe (v : ι → Space p 5) (i : ι) : Prop :=
  ∀ a : Fin p → ι, ∑ j, v (a j) = 0 → ∀ s, a s = i → ∀ t, a t = i

variable [Fact p.Prime] [Fintype ι]

theorem Safe.diagonal {i : ι} (h : Safe v i) (w : ι → ZMod p) :
    (shift v w)^[p-1] spike (v i) = w i ^ (p-1) := by
  classical
  have force (k : ℕ) (hk : k+1=p) (t : Fin k → ι) (hz : v i + ∑ j, v (t j) = 0) :
      t = fun _ ↦ i := by
    have hv' : ∀ a : Fin (k+1) → ι, ∑ j, v (a j) = 0 → ∀ s, a s = i → ∀ r, a r = i := by
      rw [hk]; exact h
    have hs : ∑ j, v ((Fin.cons i t : Fin (k+1) → ι) j) = 0 := by
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using hz
    funext j
    simpa only [Fin.cons_succ] using hv' (Fin.cons i t) hs 0 (by simp) j.succ
  rw [expand, sum_eq_single (fun _ ↦ i)]
  · have h0 : v i + (p-1) • v i = 0 := by
      rw [← succ_nsmul', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      funext j
      simp [nsmul_eq_mul]
    simp only [Finset.sum_const, Finset.prod_const,card_univ,Fintype.card_fin,h0,spike_zero,mul_one]
  · intro t _ ne
    rw [spike_off (fun hz ↦ ne (force _ (Nat.sub_add_cancel (Fact.out : p.Prime).pos) t hz)),
      mul_zero]
  · simp

theorem Safe.off {i j : ι} (h : Safe v i) (ne : i ≠ j) (w : ι → ZMod p) :
    (shift v w)^[p-2] spike (v i + v j) = 0 := by
  rw [expand]
  apply sum_eq_zero
  intro t _
  suffices v i + v j + ∑ z, v (t z) ≠ 0 by rw [spike_off this,mul_zero]
  intro hz
  have h₂ := (Fact.out : p.Prime).two_le
  have hv' : ∀ a : Fin (p-2+1+1) → ι, ∑ k, v (a k) = 0 →
      ∀ s, a s = i → ∀ r, a r = i := by
    rw [show p-2+1+1=p by omega]; exact h
  let z : Fin (p-2+1+1) → ι := Fin.cons i (Fin.cons j t)
  have hs : ∑ k, v (z k) = 0 := by
    simpa only [z,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc] using hz
  exact ne.symm (by simpa [z] using hv' z hs 0 (by simp [z]) (Fin.succ 0))

theorem localize {w : ι → ZMod p} (kill : Kills v w 5)
    (f : Fin n → ι) (inj : Function.Injective f) (safe : ∀ a, Safe v (f a))
    (many : 42 < n) {i : ι} (hi : Safe v i) : w i = 0 := by
  by_contra nz
  have h₂ := (Fact.out : p.Prime).two_le
  have h5 : Kills v w (↑(5 : ℕ)) := kill
  have hval (j : ι) : (shift v w)^[p-1] spike (v j) ≠ 0 := by
    have h := low_iterate h5 (p-1)
    have eq := (low_const h (by ring_nf; omega) (v j) (v i)).1
    rw [eq,hi.diagonal]
    exact pow_ne_zero _ nz
  apply many.not_ge
  apply MomentFive.diagonal_bound (v := v ∘ f) (low_iterate h5 (p-2)) _
  · exact fun a b ne => (safe a).off (inj.ne ne) w
  · intro j hj
    apply hval (f j)
    rw [show p-1=p-2+1 by omega, Function.iterate_succ_apply', shift]
    apply sum_eq_zero
    intro k _
    by_cases e : k = f j
    · subst k
      exact mul_eq_zero_of_right _ hj
    · rw [(safe j).off (Ne.symm e),mul_zero]
  · omega

theorem collision (v : Option (Fin n) → Space p 5) (hn : 126 ≤ n) :
    ∃ w : Option (Fin n) → ZMod p, Kills v w 5 ∧ w ≠ 0 := by
  let F (w : Option (Fin n) → ZMod p) (l : Tests 5) := ∑ i, w i * evalTest l (v i)
  have hninj : ¬Function.Injective F := by
    intro inj
    have le := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_option,Fintype.card_fin] at le
    have l := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le
    have ct : Fintype.card (Tests 5) = 126 := by
      unfold Tests
      rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
      decide
    omega
  unfold Function.Injective at hninj
  push_neg at hninj
  obtain ⟨u,w,eq,ne⟩ := hninj
  refine ⟨u-w,?_,sub_ne_zero.mpr ne⟩
  intro l hl
  have he := congrFun eq (padded l (show l.length < 5 by omega))
  simp only [F,eval_padded] at he
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,he,sub_self]

assert_kernel_only localize
assert_kernel_only collision
end Zakharov.Lattice
