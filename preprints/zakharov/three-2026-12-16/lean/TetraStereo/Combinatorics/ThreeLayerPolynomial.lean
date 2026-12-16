import TetraStereo.Combinatorics.ThreeLayerRank

/-! # Quadratic functions on a four-dimensional prime field -/
namespace Zakharov.Lattice.Layer
open Finset EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] {v : ι → Space p 4}

abbrev Pair := {j : Fin 4 × Fin 4 // j.1 ≤ j.2}
abbrev Quad (p : ℕ) := ZMod p × Space p 4 × (Pair → ZMod p)

def eval (c : Quad p) (x : Space p 4) : ZMod p :=
  c.1 + (∑ j, c.2.1 j * x j) + ∑ t, c.2.2 t * (x t.val.1 * x t.val.2)

def axis (i : Fin 4) : Space p 4 := fun k => if k = i then 1 else 0

theorem recover (c : Quad p) (t : Pair) :
    eval c (axis t.val.1 + axis t.val.2) -
      eval c (axis t.val.1) - eval c (axis t.val.2) + eval c 0 =
      if t.val.1 = t.val.2 then 2 * c.2.2 t else c.2.2 t := by
  let x : Space p 4 := axis t.val.1
  let y : Space p 4 := axis t.val.2
  let f (s : Pair) := c.2.2 s * (x s.val.1 * y s.val.2 + y s.val.1 * x s.val.2)
  have eq : eval c (x+y) - eval c x - eval c y + eval c 0 = ∑ s, f s := by
    have exp (s : Pair) : c.2.2 s * ((x+y) s.val.1 * (x+y) s.val.2) =
        c.2.2 s * (x s.val.1 * x s.val.2) + c.2.2 s * (y s.val.1 * y s.val.2) + f s := by
      simp only [f,Pi.add_apply]
      ring
    unfold eval
    simp only [exp,sum_add_distrib,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring
  have off (s : Pair) (_ : s ∈ univ) (ne : s ≠ t) : f s = 0 := by
    have ha : s.val.1 ≠ t.val.1 ∨ s.val.2 ≠ t.val.2 :=
      not_and_or.mp (fun h => ne (Subtype.ext (Prod.ext h.1 h.2)))
    have hb : s.val.1 ≠ t.val.2 ∨ s.val.2 ≠ t.val.1 := by
      by_contra! h
      apply ne
      have := t.property
      have := s.property
      exact Subtype.ext (Prod.ext (by omega) (by omega))
    rcases ha with a|a <;> rcases hb with b|b <;> simp [f,x,y,axis,a,b]
  refine eq.trans ?_
  rw [sum_eq_single_of_mem t (mem_univ _) off]
  by_cases e : t.val.1 = t.val.2
  · simp [e,f,x,y,axis,two_mul,mul_add]
  · simp [f,x,y,axis,e,Ne.symm e]

theorem inject (hp : 3 < p) : Function.Injective (eval (p:=p)) := by
  have two : (2 : ZMod p) ≠ 0 := by
    simpa using (show ((2 : ℕ) : ZMod p) ≠ 0 from
      fun h => hp.not_ge (le_trans (Nat.le_of_dvd (by decide : 0 < 2)
        ((ZMod.natCast_eq_zero_iff _ _).mp h)) (by decide)))
  intro c d eq
  have same : c.2.2 = d.2.2 := by
    funext t
    have h := recover c t
    rw [eq,recover] at h
    split at h
    · exact (mul_left_cancel₀ two h).symm
    · exact h.symm
  have z : c.1 = d.1 := by simpa [eval] using congrFun eq 0
  refine Prod.ext z (Prod.ext ?_ same)
  funext i
  simpa [eval,same,z,axis] using congrFun eq (axis i)

omit [Fintype ι] in
theorem missing (hp : 3 < p) {B : Finset ι} (small : B.card < 15) :
    ∃ c : Quad p, (∀ i ∈ B, eval c (v i) = 0) ∧ ∃ x, eval c x ≠ 0 := by
  have card : Fintype.card Pair = 10 := by decide
  let f (c : Quad p) (i : ↥B) := eval c (v i.val)
  obtain ⟨c,d,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Quad,Space,Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_fin,card,ZMod.card,←pow_add,←pow_succ']
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega))
  have diff (x) : eval (c-d) x = eval c x - eval d x := by
    simp only [eval,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sub_mul,sum_sub_distrib]
    ring
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ((inject hp).ne ne)
  refine ⟨c-d,fun i hi => ?_,x,by rw [diff]; exact sub_ne_zero.mpr hx⟩
  rw [diff,sub_eq_zero]
  exact congrFun e (⟨i,hi⟩ : ↥B)

theorem quad_kill {w : ι → ZMod p} (kw : Kills v w 3) (c : Quad p) :
    ∑ i, w i * eval c (v i) = 0 := by
  have m : ∑ i, w i = 0 := by simpa [mon] using kw [] (by simp)
  have l (j) : ∑ i, w i * v i j = 0 := by simpa [mon] using kw [j] (by simp)
  have q (j k) : ∑ i, w i * (v i j * v i k) = 0 := by
    simpa [mon] using kw [j,k] (by simp)
  have sum1 : ∑ i, w i * (∑ j, c.2.1 j * v i j) = 0 := by
    simp only [mul_sum,mul_left_comm (w _) (c.2.1 _)]
    rw [sum_comm]
    simp only [←mul_sum,l,mul_zero,sum_const_zero]
  have sum2 : ∑ i, w i * (∑ t, c.2.2 t * (v i t.val.1 * v i t.val.2)) = 0 := by
    simp only [mul_sum,mul_left_comm (w _) (c.2.2 _)]
    rw [sum_comm]
    simp only [←mul_sum,q,mul_zero,sum_const_zero]
  simp only [eval,mul_add,sum_add_distrib,←sum_mul,m,zero_mul,sum1,sum2,add_zero]

assert_kernel_only quad_kill
assert_kernel_only missing
end Zakharov.Lattice.Layer
