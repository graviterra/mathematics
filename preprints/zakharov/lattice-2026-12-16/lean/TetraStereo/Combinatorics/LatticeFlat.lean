import TetraStereo.Combinatorics.LatticeLocal

/-! # No quartic relation on a hollow four-flat and one extra site

After multiplication by each coordinate difference from the extra site,
the cubic relations on the old labels are all proportional. A nonzero
weight at an old label would therefore put every old label on a line.
-/
namespace Zakharov.Lattice
open EmptySimplex.Contraction EmptySimplexPacking Finset
variable {ι : Type} [Fintype ι] {p d : ℕ} [Fact p.Prime]

theorem cap {v : ι → Space p d} (hv : Hollow p v) :
    Fintype.card ι ≤ Fintype.card (Tests d) + 1 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨a⟩ := h
    have le := Fintype.card_le_of_injective _ (moment_injection hv a)
    simp only [Fintype.card_fun,Fintype.card_prod,ZMod.card,←pow_succ'] at le
    have v' := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le
    simpa only [Nat.add_comm] using v'

theorem small_cap {v : ι → Space p d} (hv : Hollow p v) (hd : d ≤ 4) :
    Fintype.card ι ≤ 36 := by
  refine (cap hv).trans ?_
  unfold Tests
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  interval_cases d <;> decide

theorem unique_zero {v : ι → Space p 4} (hv : Hollow p v) {w : ι → ZMod p}
    (hw : Kills v w 4) {a : ι} (ha : w a = 0) (i : ι) : w i = 0 := by
  have h := low_iterate hw (p-1)
  have e := (low_const h (by ring_nf; omega) (v i) (v a)).1
  rw [diag hv,diag hv,ha,zero_pow (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'] at e
  exact eq_zero_of_pow_eq_zero e

theorem flat_elimination {v : ι → Space p 5} (hv : Hollow p v)
    {q : Space p 5} (fresh : ∀ i, v i ≠ q) (large : 2 < Fintype.card ι)
    (r : Fin 4 → Fin 5) (hr : Hollow p (fun i j => v i (r j)))
    {w : ι → ZMod p}
    (hk : ∀ j, Kills (fun i l => v i (r l)) (fun i => w i * (v i j - q j)) 4)
    (a : ι) : w a = 0 := by
  by_contra nz
  obtain ⟨k,ne⟩ := Function.ne_iff.mp (fresh a)
  let u (j : Fin 5) (i : ι) := w i * (v i j - q j)
  have pivot : u k a ≠ 0 := mul_ne_zero nz (sub_ne_zero.mpr ne)
  have nonzero (i : ι) : w i ≠ 0 := by
    intro h
    exact pivot (unique_zero hr (hk k) (a:=i) (by simp [h]) a)
  have line (i : ι) (j : Fin 5) :
      u k a * (v i j - q j) = u j a * (v i k - q k) := by
    have kill : Kills (fun i l => v i (r l))
        (fun x => u k a * u j x - u j a * u k x) 4 := by
      intro l hl
      simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
      simp only [u,hk j l hl,hk k l hl,mul_zero,sub_zero]
    have h := unique_zero hr kill (a:=a) (by simp [mul_comm]) i
    apply mul_left_cancel₀ (nonzero i)
    change u k a * (w i * _) - u j a * (w i * _) = 0 at h
    rw [mul_left_comm (w i), mul_left_comm (w i)]
    exact sub_eq_zero.mp h
  have hone : Hollow p (fun i (_ : Fin 1) => v i k) := by
    intro t ht
    apply hv t
    have hz : ∑ b, v (t b) k = 0 := by simpa [sum_apply] using congrFun ht 0
    funext j
    have e := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun b _ => line (t b) j)
    simp only [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ZMod.natCast_self,zero_mul,sub_zero,hz,mul_zero] at e
    simpa [sum_apply] using (mul_eq_zero.mp e).resolve_left pivot
  apply large.not_ge
  refine (cap hone).trans ?_
  unfold Tests
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  decide

assert_kernel_only small_cap
assert_kernel_only flat_elimination
end Zakharov.Lattice
