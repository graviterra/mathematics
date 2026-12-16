import TetraStereo.Combinatorics.ThreeLayerPolynomial

/-! # Five affine-independent labels avoiding a nonzero quadratic -/
namespace Zakharov.Lattice.Layer
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] {v : ι → Space p 4}

theorem interpolate (c : Quad p) (x y : Space p 4) :
    eval c x = 3 * eval c (x+y) - 3 * eval c (x + (2 : ZMod p) • y) +
      eval c (x + (3 : ZMod p) • y) := by
  have split (I : Type) [Fintype I] (g : Space p 4 → I → ZMod p)
      (eq : ∀ j, g x j = 3 * g (x+y) j - 3 * g (x + (2 : ZMod p) • y) j +
        g (x + (3 : ZMod p) • y) j) :
      ∑ j, g x j = 3 * (∑ j, g (x+y) j) - 3 * (∑ j, g (x + (2 : ZMod p) • y) j) +
        ∑ j, g (x + (3 : ZMod p) • y) j := by
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun j _ => eq j
  have l := split (Fin 4) (fun z j => c.2.1 j * z j) (fun j => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring)
  have q := split Pair (fun z t => c.2.2 t * (z t.val.1 * z t.val.2)) (fun t => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring)
  unfold eval
  rw [l,q]
  ring

theorem avoiding (hp : 3 < p) {c : Quad p} {x : Space p 4} (nz : eval c x ≠ 0) :
    ∃ r : Fin 4 → ZMod p, (∀ j, r j ≠ 0) ∧ ∀ j, eval c (x + r j • axis j) ≠ 0 := by
  have nz' (k : ℕ) (hk : 0 < k) (le : k ≤ 3) : (k : ZMod p) ≠ 0 :=
    fun h => hp.not_ge ((Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).mp h)).trans le)
  have pick (j : Fin 4) : ∃ a : ZMod p, a ≠ 0 ∧ eval c (x + a • axis j) ≠ 0 := by
    by_contra! all
    have one := all 1 one_ne_zero
    have two := all 2 (by simpa using nz' 2 (by decide) (by decide))
    have three := all 3 (by simpa using nz' 3 (by decide) (by decide))
    rw [one_smul] at one
    apply nz
    rw [interpolate c x (axis j),one,two,three]
    ring
  choose r nr valid using pick
  exact ⟨r,nr,valid⟩

theorem extra_frame (hv : Hollow p v) (big : 30 < Fintype.card ι)
    {c : Quad p} (hz : ∀ i, eval c (v i) = 0) (x : Space p 4) (nx : eval c x ≠ 0)
    (r : Fin 4 → ZMod p) (nr : ∀ j, r j ≠ 0)
    (ne : ∀ j, eval c (x + r j • axis j) ≠ 0) : False := by
  let y (j : Option (Fin 4)) := j.elim x (fun k => x + r k • axis k)
  let V : ι ⊕ Option (Fin 4) → Space p 4 := Sum.elim v y
  let F (w : ι ⊕ Option (Fin 4) → ZMod p) (l : Tests 4) := ∑ i, w i * evalTest l (V i)
  have ct : Fintype.card (Tests 4) = 35 := by
    unfold Tests
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  obtain ⟨u,t,neq,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,ZMod.card,ct]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega))
  let w := u - t
  have kill : Kills V w 4 := by
    intro l hl
    have eq := congrFun he (padded l (show l.length < 4 by omega))
    simp only [F,eval_padded] at eq
    simp only [w,Pi.sub_apply,sub_mul,sum_sub_distrib,eq,sub_self]
  have low : Kills V w 3 := fun l hl => kill l (by omega)
  have moment (k : Fin 4) : Kills V (fun i => w i * (V i k - x k)) 3 := by
    intro l hl
    have h := kill (k::l) (by simp; omega)
    simp only [mon,List.map_cons,List.prod_cons] at h
    simp only [mul_sub,sub_mul,mul_assoc,sum_sub_distrib,mul_left_comm (w _) (x k),←mul_sum,
      low l hl,mul_zero,sub_zero]
    exact h
  have vanish (k : Fin 4) : w (Sum.inr (some k)) = 0 := by
    have h := quad_kill (moment k) c
    rw [Fintype.sum_sum_type,Fintype.sum_option] at h
    simp only [V,Sum.elim_inl,Sum.elim_inr,hz,mul_zero,zero_mul,sum_const_zero,zero_add,y,
      Option.elim,sub_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left] at h
    rw [sum_eq_single_of_mem k (mem_univ _) (fun j _ hj => by simp [axis,Ne.symm hj])] at h
    have z := (mul_eq_zero.mp h).resolve_right (ne k)
    exact (mul_eq_zero.mp z).resolve_right (by simpa [axis] using nr k)
  have all (j : Option (Fin 4)) : w (Sum.inr j) = 0 := by
    cases j with
    | some k => exact vanish k
    | none =>
      have h := quad_kill low c
      rw [Fintype.sum_sum_type,Fintype.sum_option] at h
      simp only [V,Sum.elim_inl,Sum.elim_inr,hz,vanish,zero_mul,mul_zero,sum_const_zero,
        zero_add,add_zero,y,Option.elim] at h
      exact (mul_eq_zero.mp h).resolve_right nx
  have old : Kills v (fun i => w (Sum.inl i)) 4 := by
    intro l hl
    have h := kill l hl
    simpa only [Fintype.sum_sum_type,all,zero_mul,sum_const_zero,add_zero,V,
      Sum.elim_inl] using h
  have oldZ : (fun i => w (Sum.inl i)) = 0 := by
    by_contra e
    have := layer_cubic_small hv old e
    omega
  apply neq
  apply sub_eq_zero.mp
  funext i
  cases i with
  | inl i => exact congrFun oldZ i
  | inr j => exact all j

assert_kernel_only extra_frame
end Zakharov.Lattice.Layer
