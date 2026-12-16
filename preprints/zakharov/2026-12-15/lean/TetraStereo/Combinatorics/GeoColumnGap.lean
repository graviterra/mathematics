import TetraStereo.Combinatorics.GeoColumn

/-!
# Bounding four-label affine dependences

Each selected label has a distribution over a common planar lattice
point giving it mass at least 1/216. Averaging the four distributions
allows a perturbation by a signed dependence divided by 4 · 216².
The bound is valid even when some labels coincide.
-/
namespace Zakharov.Slice
open Family Finset
variable {n : ℕ} {b : Fin 3 → Row (Fin n)} {u v : ℤ}

theorem positive_column (strong : ∀ i, ∃ μ : Fin n → ℝ, Column b u v μ ∧ 1/216 ≤ μ i)
    (nonempty : 0 < n) : ∃ θ : Fin n → ℝ, (∀ i, 0 < θ i) ∧ Column b u v θ := by
  choose μ hμ hm using strong
  let θ := fun j => (∑ i, μ i j) / (n:ℝ)
  have hn : (0:ℝ) < n := by exact_mod_cast nonempty
  have hp (j) : 0 < θ j := by
    apply div_pos _ hn
    exact sum_pos' (fun i _ => (hμ i).1 j)
      ⟨j,mem_univ _,lt_of_lt_of_le (by norm_num) (hm j)⟩
  have avg (r : Row (Fin n)) (a : ℤ) (h : ∀ i, ∑ j, μ i j * (r j : ℝ) = a) :
      ∑ j, θ j * (r j : ℝ) = a := by
    simp only [θ,div_mul_eq_mul_div,column_sum_div,sum_mul]
    rw [sum_comm]
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hn.ne']
  refine ⟨θ,hp,fun i => (hp i).le,?_,avg _ _ (fun i => (hμ i).2.2.1),
    avg _ _ (fun i => (hμ i).2.2.2)⟩
  unfold θ
  rw [column_sum_div,sum_comm]
  simp only [show ∀ i, ∑ j, μ i j = 1 from fun i => (hμ i).2.1,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,div_self hn.ne']

private theorem average_four {P Q R S : Fin n → ℝ}
    (hp : Column b u v P) (hq : Column b u v Q) (hr : Column b u v R)
    (hs : Column b u v S) : Column b u v (fun t => (P t + Q t + R t + S t)/4) := by
  refine ⟨fun t => ?_,?_,?_,?_⟩
  · exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (hp.1 t) (hq.1 t)) (hr.1 t))
      (hs.1 t)) (by norm_num)
  · rw [column_sum_div,sum_add_distrib,sum_add_distrib,sum_add_distrib,hp.2.1,hq.2.1,
      hr.2.1,hs.2.1]
    norm_num
  · simp only [div_mul_eq_mul_div,column_sum_div,add_mul,sum_add_distrib,hp.2.2.1,
      hq.2.2.1,hr.2.2.1,hs.2.2.1]
    ring
  · simp only [div_mul_eq_mul_div,column_sum_div,add_mul,sum_add_distrib,hp.2.2.2,
      hq.2.2.2,hr.2.2.2,hs.2.2.2]
    ring

private theorem enough {P : Fin n → ℝ} (hp : Column b u v P)
    {i : Fin n} (large : 1/216 ≤ P i) {a : ℤ} (bound : |a| ≤ 216) (t : Fin n) :
    0 ≤ 46656 * P t + (if t = i then (a:ℝ) else 0) := by
  split
  · next eq =>
      subst t
      have lo : (-216:ℝ) ≤ a := by exact_mod_cast (abs_le.mp bound).1
      linarith
  · linarith [(hp.1 t)]

theorem four_gap (h : HollowImage b)
    (strong : ∀ i, ∃ μ : Fin n → ℝ, Column b u v μ ∧ 1/216 ≤ μ i)
    (i j k l : Fin n) (a b' c d : ℤ)
    (ha : |a| ≤ 216) (hb : |b'| ≤ 216) (hc : |c| ≤ 216) (hd : |d| ≤ 216)
    (total : a+b'+c+d = 0)
    (eq : ∀ r : Fin 3, r ≠ 2 → a*b r i + b'*b r j + c*b r k + d*b r l = 0) :
    |a*b 2 i + b'*b 2 j + c*b 2 k + d*b 2 l| ≤ 186624 := by
  obtain ⟨θ,pos,center⟩ := positive_column strong (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨P,hp,p⟩ := strong i
  obtain ⟨Q,hq,q⟩ := strong j
  obtain ⟨R,hr,r⟩ := strong k
  obtain ⟨S,hs,s⟩ := strong l
  let V := fun t => (P t + Q t + R t + S t)/4
  have base : Column b u v V := average_four hp hq hr hs
  let W := fun t => V t + ((if t = i then (a:ℝ) else 0) + (if t = j then (b':ℝ) else 0)
    + (if t = k then (c:ℝ) else 0) + (if t = l then (d:ℝ) else 0))/186624
  have shift (f : Fin n → ℝ) : ∑ t, W t * f t = (∑ t, V t * f t) +
      ((a:ℝ)*f i + b'*f j + c*f k + d*f l)/186624 := by
    simp [W,add_mul,div_mul_eq_mul_div,sum_add_distrib,column_sum_div,ite_mul]
  have fix (r : Fin 3) (ne : r ≠ 2) :
      ∑ t, W t * (b r t : ℝ) = ∑ t, V t * (b r t : ℝ) := by
    have zero : (a:ℝ)*b r i + b'*b r j + c*b r k + d*b r l = 0 := by
      exact_mod_cast eq r ne
    rw [shift,zero,zero_div,add_zero]
  have pert : Column b u v W := by
    refine ⟨fun t => ?_,?_,(fix 0 (by decide)).trans base.2.2.1,
      (fix 1 (by decide)).trans base.2.2.2⟩
    · unfold W V
      linarith only [enough hp p ha t,enough hq q hb t,enough hr r hc t,enough hs s hd t]
    · have tot : (a:ℝ)+b'+c+d = 0 := by exact_mod_cast total
      simpa only [mul_one,base.2.1,tot,zero_div,add_zero] using shift (fun _ => 1)
  have gap := column_gap h pos center pert base
  rw [shift,add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 186624),
    div_le_iff₀ (by norm_num),one_mul] at gap
  exact_mod_cast gap

assert_kernel_only positive_column
assert_kernel_only four_gap
end Zakharov.Slice
