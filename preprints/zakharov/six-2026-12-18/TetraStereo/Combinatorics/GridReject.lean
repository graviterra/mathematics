import TetraStereo.Combinatorics.GridMix

/-! Kernel checks for incompatible cells, including the two unbounded tails. -/
namespace Zakharov.Slice.Spatial.Grid
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

def rejects (w p q r : Box) (a c d : ℤ) (f g : Bool) : Bool :=
  let t := a+c+d
  let z := a*p.2.2+c*q.2.2+d*r.2.2
  let hi := a*p.2.2+c*(q.2.2 + span f)+d*(r.2.2+span g)
  decide (0 < a ∧ 0 ≤ c ∧ 0 ≤ d ∧
    a*p.1+c*q.1+d*r.1 = t*w.1 ∧
    a*p.2.1+c*q.2.1+d*r.2.1 = t*w.2.1 ∧
    ((p.2.2 ≠ -4 ∧ (q.2.2 ≠ -4 ∨ f) ∧ (r.2.2 ≠ -4 ∨ g) ∧
      (t*(w.2.2+1) < z ∨ (g ∧ 0 < d ∧ t*(w.2.2+1) ≤ z))) ∨
    (p.2.2 ≠ 5 ∧ (q.2.2 ≠ 5 ∨ f) ∧ (r.2.2 ≠ 5 ∨ g) ∧
      (hi < t*w.2.2 ∨ (g ∧ 0 < d ∧ hi ≤ t*w.2.2)))))

theorem reject_sound (ho : HollowImage b) {w p q r : Box} {a c d : ℤ} {f g : Bool}
    (hw : Wall b w) (P : Sample b p false) (Q : Sample b q f) (R : Sample b r g)
    (valid : rejects w p q r a c d f g) : False := by
  obtain ⟨α,hα,p1,p2,_⟩ := P.realize ho
  obtain ⟨β,hβ,q1,q2,_⟩ := Q.realize ho
  obtain ⟨γ,hγ,r1,r2,r3⟩ := R.realize ho
  simp only [rejects,decide_eq_true_eq] at valid
  obtain ⟨ha,hc,hd,X,Y,fail⟩ := valid
  have ⟨lo,hi⟩ := mix_bounds hw (a:=a) (c:=c) (d:=d) ⟨ha,hc,hd,X,Y⟩ hα hβ hγ
  have A : 0 ≤ (a:ℝ) := by exact_mod_cast ha.le
  have C : 0 ≤ (c:ℝ) := by exact_mod_cast hc
  have D : 0 ≤ (d:ℝ) := by exact_mod_cast hd
  rcases fail with ⟨i,j,k,e⟩|⟨i,j,k,e⟩
  · have left := add_le_add (mul_le_mul_of_nonneg_left (p1 (.inl i)) A)
      (mul_le_mul_of_nonneg_left (q1 j) C)
    rcases e with large|⟨g',pos,large⟩
    · have h := (add_le_add left (mul_le_mul_of_nonneg_left (r1 k) D)).trans hi
      exact large.not_ge (by exact_mod_cast h)
    · have lt := mul_lt_mul_of_pos_left (r3 g').1 (show 0 < (d:ℝ) by exact_mod_cast pos)
      have h := (add_lt_add_of_le_of_lt left lt).trans_le hi
      exact large.not_gt (by exact_mod_cast h)
  · have small := p2 (.inl i)
    simp [span] at small
    have left := add_le_add (mul_le_mul_of_nonneg_left small A)
      (mul_le_mul_of_nonneg_left (q2 j) C)
    rcases e with large|⟨g',pos,large⟩
    · have h := lo.trans (add_le_add left (mul_le_mul_of_nonneg_left (r2 k) D))
      exact large.not_ge (by exact_mod_cast h)
    · have lt := mul_lt_mul_of_pos_left (r3 g').2 (show 0 < (d:ℝ) by exact_mod_cast pos)
      have h := lo.trans_lt (add_lt_add_of_le_of_lt left lt)
      exact large.not_gt (by exact_mod_cast h)

assert_kernel_only reject_sound
end Zakharov.Slice.Spatial.Grid
