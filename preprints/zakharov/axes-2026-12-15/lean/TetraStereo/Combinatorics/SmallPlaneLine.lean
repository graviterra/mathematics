import TetraStereo.Combinatorics.SmallPlaneField

/-! # A terminal line has at most two levels -/
namespace Zakharov.Last
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n d p k t : ℕ}

private theorem weights (v : Fin n → ℝ) (a b : Fin n) (ha : v a < 0) (hb : 0 < v b) :
    ∃ θ : Fin n → ℝ, (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧ ∑ i, θ i * v i = 0 := by
  let s := ∑ i, v i
  have choose (t : Fin n) (q : ℝ) (hq : 0 ≤ q) (eq : q * v t = -s) :
      ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i * v i = 0 := by
    refine ⟨fun i => 1 + if i=t then q else 0,fun i => ?_,?_⟩
    · dsimp only
      split <;> linarith
    · simp only [add_mul,one_mul,ite_mul,zero_mul,sum_add_distrib]
      rw [sum_ite_eq' _ t,if_pos (mem_univ _),eq]
      exact add_neg_cancel _
  have raw : ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i * v i = 0 := by
    rcases le_total 0 s with hs|hs
    · exact choose a (-s/v a) (div_nonneg_of_nonpos (by linarith) ha.le)
        (div_mul_cancel₀ _ ha.ne)
    · exact choose b (-s/v b) (div_nonneg (by linarith) hb.le) (div_mul_cancel₀ _ hb.ne')
  obtain ⟨w,hw,he⟩ := raw
  have pos : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) ⟨a,mem_univ _⟩
  exact ⟨fun i => w i / ∑ j, w j, fun i => div_pos (hw i) pos,
    by rw [←sum_div,div_self pos.ne'],by simp only [div_mul_eq_mul_div,←sum_div,he,zero_div]⟩

theorem hollow_line (o : Fin n) (hk : k ≤ 1) {b : Fin k → Row (Fin n)}
    (hb : HollowImage b) :
    ∃ l, ∃ i j, b l i ≠ b l j ∧ ∀ x, b l x = b l i ∨ b l x = b l j := by
  let point : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro e; subst n; exact Fin.elim0 o))
  have pos (i) : 0 < point i := one_div_pos.mpr hn
  have mass : ∑ i, point i = 1 := by simp [point,hn.ne']
  interval_cases k
  · exact (hb point pos mass 0 (fun j => Fin.elim0 j)).elim
  let r := b 0
  obtain ⟨a,_,ha⟩ := univ.exists_min_image r ⟨o,mem_univ _⟩
  obtain ⟨c,_,hc⟩ := univ.exists_max_image r ⟨o,mem_univ _⟩
  have ne : r a ≠ r c := by
    intro e
    have con (i) : r i = r a := le_antisymm ((hc i (mem_univ _)).trans_eq e.symm)
      (ha i (mem_univ _))
    refine hb point pos mass (fun _ => r a) ?_
    intro l
    fin_cases l
    change ∑ i, point i * (r i : ℝ) = (r a : ℝ)
    simp only [con,←sum_mul,mass,one_mul]
  refine ⟨0,a,c,ne,fun j => ?_⟩
  change r j = r a ∨ r j = r c
  by_contra! h
  have ha' := lt_of_le_of_ne (ha j (mem_univ _)) h.1.symm
  have hc' := lt_of_le_of_ne (hc j (mem_univ _)) h.2
  obtain ⟨θ,hθ,tot,zero⟩ := weights (fun i => (r i:ℝ)-r j) a c
    (sub_neg.mpr (by exact_mod_cast ha')) (sub_pos.mpr (by exact_mod_cast hc'))
  refine hb θ hθ tot (fun _ => r j) ?_
  intro l
  fin_cases l
  simpa only [mul_sub,sum_sub_distrib,←sum_mul,tot,one_mul,sub_eq_zero] using zero

theorem small_line_prime [Fact p.Prime] (hp : 2^1048576 < p)
    {X : Fin n → Fin (d+1) → ZMod p} (hX : Hollow p X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows 126 A) (ht : Short.terminal A)
    (hf : ∀ i, Short.affine X (A.row i)) (h : t ≤ 1) : n ≤ 2 * weak p d := by
  by_contra! hn
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨k,hk,b,_,ho,hm,_⟩ := saturated_projection o ha ht
  obtain ⟨l,i,j,ne,vals⟩ := hollow_line o (hk.trans h) ho
  exact hn.not_ge (two_levels_prime hX ha (small_cost_prime hp (by omega)) hf (hm l) ne vals)

private theorem delete_flat {X : Configuration (Fin n) (d+1)} (hx : UnitConfig X)
    (u : Fin (d+1) → ℚ) (k : Fin (d+1)) (hk : u k ≠ 0) (c : ℚ)
    (eq : ∀ i, ∑ j, u j * (X i j : ℚ) = c) :
    UnitConfig (fun i j => X i (k.succAbove j)) := by
  intro w hw
  let D (j) := (∑ i, (X (w.left i) j : ℚ)) -
    (w.len : ℚ) * ∑ i, (w.coeff i : ℚ) * X (w.right i) j
  have cut (j : Fin d) : D (k.succAbove j) = 0 := by
    have he := hw j
    unfold Comparison.agrees at he
    apply sub_eq_zero.mpr
    exact_mod_cast he
  have zero : ∑ j, u j * D j = 0 := by
    have hm : ∑ i, (w.coeff i : ℚ) = 1 := by exact_mod_cast w.mass
    simp only [D,mul_sub,sum_sub_distrib,mul_left_comm (u _) (w.len:ℚ),
      ←mul_sum (a := (w.len:ℚ))]
    simp only [mul_sum, mul_left_comm (u _) (w.coeff _:ℚ)]
    rw [sum_comm, sum_comm (f := fun j i =>
      (w.len:ℚ) * ((w.coeff i:ℚ) * (u j * (X (w.right i) j : ℚ))))]
    simp only [←mul_sum,eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←sum_mul,hm,one_mul,sub_self]
  rw [Fin.sum_univ_succAbove _ k] at zero
  simp only [cut,mul_zero,sum_const_zero,add_zero] at zero
  have all (j) : D j = 0 := by
    by_cases e : j = k
    · exact e.symm ▸ (mul_eq_zero.mp zero).resolve_left hk
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq e
    exact cut a
  apply hx w
  intro j
  have h := sub_eq_zero.mp (all j)
  unfold Comparison.agrees
  exact_mod_cast h

theorem level_integral {X : Configuration (Fin n) (d+1)} (hX : UnitConfig X)
    {r : Row (Fin n)} (hr : Short.affine (fun a j => (X a j : ℚ)) r) {i j : Fin n}
    (hne : r i ≠ r j) (S : Finset (Fin n)) (c : ℤ) (hc : ∀ i ∈ S, r i = c) :
    S.card ≤ L d := by
  obtain ⟨v,u,he⟩ := hr
  have ex : ∃ k, u k ≠ 0 := by
    by_contra! no
    have same : (r i : ℚ) = r j := by rw [he,he]; simp [no]
    exact hne (by exact_mod_cast same)
  obtain ⟨k,hk⟩ := ex
  let g := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have gc (t) : r (g t) = c := hc _ (S.equivFin.symm t).property
  apply le_csSup (lBounded d)
  refine ⟨_,delete_flat (unit_reindex hX g) u k hk ((c:ℚ)-v) (fun t => ?_)⟩
  rw [←gc t,he,add_sub_cancel_left]

theorem small_line {X : Configuration (Fin n) (d+1)} (hX : UnitConfig X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows 126 A) (ht : Short.terminal A)
    (hf : ∀ i, Short.affine (fun a j => (X a j : ℚ)) (A.row i)) (h : t ≤ 1) :
    n ≤ 2 * L d := by
  by_contra! hn
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨k,hk,b,_,ho,hm,_⟩ := saturated_projection o ha ht
  obtain ⟨l,i,j,ne,vals⟩ := hollow_line o (hk.trans h) ho
  have hr : Short.affine (fun a j => (X a j : ℚ)) (b l) :=
    ShortTarget.affine_span (A.map (Int.castRingHom ℚ)) _ hf _ (hm l)
  let S := univ.filter fun q => b l q = b l i
  have a := level_integral hX hr ne S (b l i) (fun _ hq => (mem_filter.mp hq).2)
  have c := level_integral hX hr ne Sᶜ (b l j) (fun q hq =>
    (vals q).resolve_left fun eq => mem_compl.mp hq (mem_filter.mpr ⟨mem_univ _,eq⟩))
  have tot : S.card + Sᶜ.card = n := by simp
  omega

assert_kernel_only hollow_line
assert_kernel_only small_line_prime
assert_kernel_only level_integral
assert_kernel_only small_line
end Zakharov.Last
