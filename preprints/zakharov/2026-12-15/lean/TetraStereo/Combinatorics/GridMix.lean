import TetraStereo.Combinatorics.GridWalls

/-! A height constraint on any three weighted columns. -/
namespace Zakharov.Slice.Spatial.Grid
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

def Mix (w p q r : Box) (a c d : ℤ) :=
  0 < a ∧ 0 ≤ c ∧ 0 ≤ d ∧
  a*p.1+c*q.1+d*r.1 = (a+c+d)*w.1 ∧
  a*p.2.1+c*q.2.1+d*r.2.1 = (a+c+d)*w.2.1

theorem mix_bounds {w p q r : Box} {a c d : ℤ} (hw : Wall b w)
    (h : Mix w p q r a c d)
    {α β γ : Fin m → ℝ} (P : Column b p.1 p.2.1 α) (Q : Column b q.1 q.2.1 β)
    (R : Column b r.1 r.2.1 γ) :
    (((a+c+d)*w.2.2 : ℤ):ℝ) ≤ a*height b α+c*height b β+d*height b γ ∧
    a*height b α+c*height b β+d*height b γ ≤ (((a+c+d)*(w.2.2+1) : ℤ):ℝ) := by
  obtain ⟨ha,hc,hd,hx,hy⟩ := h
  let D := (a:ℝ)+c+d
  have pos : 0 < D := by unfold D; exact_mod_cast (show 0 < a+c+d by omega)
  let θ := fun i => ((a:ℝ)*α i+c*β i+d*γ i)/D
  have sum (f : Row (Fin m)) :
      D * (∑ i, θ i * (f i : ℝ)) =
      a*(∑ i, α i * (f i : ℝ)) + c*(∑ i, β i * (f i : ℝ)) + d*(∑ i, γ i * (f i : ℝ)) := by
    simp only [θ,div_mul_eq_mul_div,column_sum_div,mul_div_cancel₀ _ pos.ne',
      add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  have H : Column b w.1 w.2.1 θ := by
    refine ⟨fun i => div_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by exact_mod_cast ha.le) (P.1 i))
      (mul_nonneg (by exact_mod_cast hc) (Q.1 i)))
      (mul_nonneg (by exact_mod_cast hd) (R.1 i))) pos.le,?_,?_,?_⟩
    · simp only [θ,column_sum_div,sum_add_distrib,← mul_sum,P.2.1,Q.2.1,R.2.1,mul_one]
      exact div_self pos.ne'
    · apply mul_left_cancel₀ pos.ne'
      rw [sum,P.2.2.1,Q.2.2.1,R.2.2.1]
      unfold D
      exact_mod_cast hx
    · apply mul_left_cancel₀ pos.ne'
      rw [sum,P.2.2.2,Q.2.2.2,R.2.2.2]
      unfold D
      exact_mod_cast hy
  obtain ⟨lo,hi⟩ := hw.2 θ H
  have lower := mul_le_mul_of_nonneg_left lo pos.le
  have upper := mul_le_mul_of_nonneg_left hi pos.le
  unfold height at lower upper ⊢
  rw [sum] at lower upper
  push_cast
  exact ⟨lower,upper⟩

def cell (b : Fin 3 → Row (Fin m)) (i : Fin m) : Box :=
  (b 0 i,b 1 i,max (-4) (min 5 (b 2 i)))

def span (g : Bool) : ℤ := if g then 1 else 0

def Sample (b : Fin 3 → Row (Fin m)) (p : Box) (g : Bool) :=
  if g then Wall b p else ∃ i, cell b i = p

theorem Sample.realize (ho : HollowImage b) {p : Box} {g : Bool} (h : Sample b p g) :
    ∃ α, Column b p.1 p.2.1 α ∧
      (p.2.2 ≠ -4 ∨ g → (p.2.2:ℝ) ≤ height b α) ∧
      (p.2.2 ≠ 5 ∨ g → height b α ≤ ((p.2.2 + span g : ℤ):ℝ)) ∧
      (g → (p.2.2:ℝ) < height b α ∧ height b α < ((p.2.2 + span g : ℤ):ℝ)) := by
  cases g with
  | true =>
    change Wall b p at h
    obtain ⟨α,pos,col⟩ := h.1
    have both := h.strict ho col pos
    have hi : height b α < ((p.2.2+span true:ℤ):ℝ) := by simpa [span] using both.2
    exact ⟨α,col,fun _ => both.1.le,fun _ => hi.le,fun _ => ⟨both.1,hi⟩⟩
  | false =>
    change ∃ i, cell b i = p at h
    obtain ⟨i,rfl⟩ := h
    refine ⟨fun j => if j=i then 1 else 0,?_,?_,?_,by simp⟩
    · simp [Column,cell,ite_mul]
      intro j
      split <;> norm_num
    · intro h
      have eq : height b (fun j => if j=i then 1 else 0) = (b 2 i : ℝ) := by
        simp [height,ite_mul]
      rw [eq]
      norm_cast
      simp only [cell,Bool.false_eq_true,or_false] at h ⊢
      omega
    · intro h
      have eq : height b (fun j => if j=i then 1 else 0) = (b 2 i : ℝ) := by
        simp [height,ite_mul]
      rw [eq]
      norm_cast
      simp only [cell,Bool.false_eq_true,or_false,span,if_false] at h ⊢
      omega

assert_kernel_only mix_bounds
assert_kernel_only Sample.realize
end Zakharov.Slice.Spatial.Grid
