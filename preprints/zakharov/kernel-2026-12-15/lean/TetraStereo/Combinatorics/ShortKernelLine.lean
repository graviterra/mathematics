import TetraStereo.Combinatorics.ShortLastThree
import TetraStereo.Combinatorics.SmallPlanePrime

/-!
# A balanced ternary reading is independent of a terminal plane

Normalize the saturated plane first. A nonconstant integral form on
the doubled triangle with values in {-1,0,1} attains one extreme at a
single site. At most two labels lie there, ruling out three equal levels.
-/
namespace Zakharov.Last
open Finset Family Family.Plane
open scoped Classical

private theorem kernel_levels (v : Row (Fin 9))
    (hb : ∀ i, (v i).natAbs ≤ 1)
    (hm : ∀ c : ℤ, #(univ.filter fun i => v i = c) ≤ 3) (j : Fin 9) :
    3 ≤ #(univ.filter fun i => v i = v j) := by
  have val (i) : v i = -1 ∨ v i = 0 ∨ v i = 1 := by have := hb i; omega
  have total : #(univ.filter fun i => v i = -1) + #(univ.filter fun i => v i = 0) +
      #(univ.filter fun i => v i = 1) = 9 := by
    have e (i) : (if v i = -1 then 1 else 0 : ℕ) + (if v i = 0 then 1 else 0) +
        (if v i = 1 then 1 else 0) = 1 := by
      rcases val i with h|h|h <;> norm_num [h]
    simpa only [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] using sum_congr (s₁:=univ) rfl (fun i _ => e i)
  have := hm (-1)
  have := hm 0
  have := hm 1
  rcases val j with h|h|h <;> rw [h] <;> omega

private theorem kernel_triangle {x y v : Row (Fin 9)} (ht : Triangle x y)
    (cap : ∀ u w, pop x y u w ≤ 2) (hb : ∀ i, (v i).natAbs ≤ 1)
    (hm : ∀ c : ℤ, #(univ.filter fun i => v i = c) ≤ 3) (hf : Form x y v) : False := by
  obtain ⟨i,ix,iy⟩ := ht.2.1
  obtain ⟨j,jx,jy⟩ := ht.2.2.1
  obtain ⟨k,kx,ky⟩ := ht.2.2.2
  have iso (u w : ℤ) (s : Fin 9) (hs : ∀ t, v t = v s → x t = u ∧ y t = w) : False := by
    have le : #(univ.filter fun t => v t = v s) ≤ pop x y u w :=
      card_le_card fun t ht => mem_filter.mpr ⟨mem_univ _,hs t (mem_filter.mp ht).2⟩
    exact (show ¬ (3:ℕ) ≤ 2 by decide)
      ((kernel_levels v hb hm s).trans (le.trans (cap u w)))
  obtain ⟨a,b,c,e⟩ := hf
  have hi := hb i
  have hj := hb j
  have hk := hb k
  rw [e,ix,iy] at hi
  rw [e,jx,jy] at hj
  rw [e,kx,ky] at hk
  simp only [mul_zero,zero_add,add_zero] at hi hj hk
  have cases : (a=0 ∧ b=0) ∨ (a≠0 ∧ b=0) ∨ (a=0 ∧ b≠0) ∨ (a≠0 ∧ a=b) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨ha,rfl⟩|⟨rfl,hb'⟩|⟨ha,rfl⟩
  · have bad := hm c
    simp [e] at bad
  · apply iso 2 0 j
    intro t he
    simp only [e,zero_mul,add_zero,add_left_inj,mul_right_inj' ha,jx] at he
    have := ht.1 t
    omega
  · apply iso 0 2 k
    intro t he
    simp only [e,zero_mul,zero_add,add_left_inj,mul_right_inj' hb',ky] at he
    have := ht.1 t
    omega
  · apply iso 0 0 i
    intro t he
    simp only [e,← mul_add,add_left_inj,mul_right_inj' ha,ix,iy] at he
    have := ht.1 t
    omega

variable {p : ℕ} [Fact p.Prime] {X : Fin 9 → Fin 3 → ZMod p}
  {A : Matrix (Fin (2+1)) (Fin 9) ℤ}

private theorem line_rational (hp : 2^1048576 < p) (h : Root X A)
    (v : Row (Fin 9)) (hv : Short.affine X v) (hb : ∀ i, (v i).natAbs ≤ 1)
    (span : (fun i => (v i : ZMod p)) ∈
      Submodule.span (ZMod p) (Set.range (A.map (Int.castRingHom (ZMod p))).row)) :
    (fun i => (v i : ℚ)) ∈ integralRows A := by
  by_contra ne
  obtain ⟨M,hm,ho,hs,_,old,last⟩ := ShortExtend.append_last A (Short.cap 126)
    (Short.affine X) v h.1.independent ne h.1.one h.1.small h.2.2
    (fun i => (hb i).trans (by decide +kernel)) hv
  have rows : Short.Rows 126 M := ⟨hm,ho,hs⟩
  have hi := ShortMinors.independent_mod M (Short.bounds 126 3) rows.bound hm
    ((Short.product 126 3).trans_lt (small_cost_prime hp (by decide)))
  have eo : Fin.init (M.map (Int.castRingHom (ZMod p))).row =
      (A.map (Int.castRingHom (ZMod p))).row := by
    funext i j
    exact congrArg (fun r : Row (Fin 9) => (r j : ZMod p)) (old i)
  have el : (M.map (Int.castRingHom (ZMod p))).row (Fin.last (2+1)) =
      (fun j => (v j : ZMod p)) := by
    funext j
    exact congrArg (fun r : Row (Fin 9) => (r j : ZMod p)) last
  rw [linearIndependent_fin_succ',eo,el] at hi
  exact hi.2 span

theorem line_independent (hp : 2^1048576 < p) (hX : EmptySimplexPacking.Hollow p X)
    (v : Row (Fin 9)) (hv : Short.affine X v) (hb : ∀ i, (v i).natAbs ≤ 1)
    (hm : ∀ c : ℤ, #(univ.filter fun i => v i = c) ≤ 3)
    (h : Root X A) : (fun i => (v i : ZMod p)) ∉
      Submodule.span (ZMod p) (Set.range (A.map (Int.castRingHom (ZMod p))).row) := by
  intro span
  have lim := small_cost_prime hp (show 2 ≤ 6 by decide)
  have many : 2 * weak p 2 < 9 := by rw [two]; decide
  obtain ⟨k,hk,b,full,ho,mem,gen⟩ := saturated_projection 0 h.1 h.2.1
  have hi : 2 ≤ k := by
    by_contra! low
    obtain ⟨l,i,j,ne,vals⟩ := hollow_line 0 (by omega) ho
    exact many.not_ge (two_levels_prime (d:=2) hX h.1 lim h.2.2 (mem l) ne vals)
  obtain rfl : k = 2 := le_antisymm hk hi
  have fiber (S : Finset (Fin 9)) (z : Fin 2 → ℤ)
      (hz : ∀ i ∈ S, ∀ l, b l i = z l) : S.card ≤ 2 :=
    (count_fiber (d:=1) hX h.1 lim h.2.2 gen S z hz).trans one.le
  have count : 4 < #(univ.image fun i l => b l i) := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ 2 fun z _ =>
      fiber _ z fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    omega
  have wide : Wide (b 0) (b 1) := by
    intro a c nz s u vals
    let r (i) := a*b 0 i + c*b 1 i
    obtain ⟨j,hj⟩ : ∃ j, r 0 ≠ r j := by
      by_contra! he
      have lo := (full (-(r 0)) ![a,c] fun j => by
        rw [he j]
        simp only [r,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_cancel]).2
      exact nz.elim (fun hn => hn (lo 0)) (fun hn => hn (lo 1))
    have hr : (fun i => (r i : ℚ)) ∈ integralRows A := by
      simpa [r,Pi.smul_def,Pi.add_def] using (integralRows A).add_mem
        ((integralRows A).smul_mem (a:ℚ) (mem 0)) ((integralRows A).smul_mem (c:ℚ) (mem 1))
    refine many.not_ge (two_levels_prime (d:=2) hX h.1 lim h.2.2 hr hj ?_)
    intro l
    change ∀ l, r l = s ∨ r l = u at vals
    have := vals 0
    have := vals j
    have := vals l
    omega
  obtain ⟨x,y,fr,tri,_⟩ := classify b ho count wide
  have pop_le (u w : ℤ) : pop x y u w ≤ 2 := by
    obtain ⟨a,c,r,hr⟩ := fr.xform
    obtain ⟨d,g,s,hs⟩ := fr.yform
    apply fiber _ ![a*u+c*w+r,d*u+g*w+s]
    intro i hi l
    obtain ⟨hx,hy⟩ := (mem_filter.mp hi).2
    fin_cases l
    · change b 0 i = a*u+c*w+r
      rw [hr,hx,hy]
    · change b 1 i = d*u+g*w+s
      rw [hs,hx,hy]
  obtain ⟨c,u,hu⟩ := gen v (line_rational hp h v hv hb span)
  have form : Form (b 0) (b 1) v := by
    refine ⟨u 0,u 1,c,fun i => ?_⟩
    rw [hu,Fin.sum_univ_two,add_comm c]
  exact kernel_triangle tri pop_le hb hm (form.comp fr.xform fr.yform)

assert_kernel_only line_independent
#print axioms Zakharov.Last.line_independent
end Zakharov.Last
