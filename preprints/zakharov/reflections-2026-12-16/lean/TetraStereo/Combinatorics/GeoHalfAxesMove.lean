import TetraStereo.Combinatorics.GeoSliceReduction

/-! # Unimodular transformations with even translation in doubled coordinates -/

namespace Zakharov.Slice
open Finset Family
variable {m : ℕ}

theorem planar_move {p : Fin 2 → Row (Fin m)}
    {a b c d r s g : ℤ} (det : g*(a*d-b*c)=1)
    {x y : Row (Fin m)}
    (hx : ∀ i, x i = a*p 0 i + b*p 1 i + 2*r)
    (hy : ∀ i, y i = c*p 0 i + d*p 1 i + 2*s) :
    ∃ M : Move, M.ok ∧ (∀ q, M.apply q 2 = q 2) ∧
    (∀ i, M.twice (p 0 i) (p 1 i) 0 = x i) ∧ (∀ i, M.twice (p 0 i) (p 1 i) 1 = y i) := by
  let M : Move := ⟨![![a,b,0],![c,d,0],![0,0,1]],![r,s,0],
    ![![g*d,-g*b,0],![-g*c,g*a,0],![0,0,1]]⟩
  refine ⟨M,?_,?_,?_,?_⟩
  · simp only [M,Move.ok,Bool.and_eq_true,decide_eq_true_eq]
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ] <;> first | ring1 | linear_combination det
  · intro q
    simp [M,Move.apply,Fin.sum_univ_succ]
  · intro i
    simp [M,Move.twice,Move.apply,Fin.sum_univ_succ,hx]
    ring
  · intro i
    simp [M,Move.twice,Move.apply,Fin.sum_univ_succ,hy]
    ring

theorem planar_full {p : Fin 2 → Row (Fin m)} (hf : Full p)
    {a b c d r s g : ℤ} (det : g*(a*d-b*c)=1)
    {x y : Row (Fin m)}
    (hx : ∀ i, x i = a*p 0 i + b*p 1 i + 2*r)
    (hy : ∀ i, y i = c*p 0 i + d*p 1 i + 2*s) : Full ![x,y] := by
  intro h t eq
  have e (i) : h+2*(t 0*r+t 1*s) + ((t 0*a+t 1*c)*p 0 i+(t 0*b+t 1*d)*p 1 i) = 0 := by
    have hi := eq i
    simp [Fin.sum_univ_two,hx,hy] at hi
    linear_combination hi
  obtain ⟨z,l⟩ := hf (h+2*(t 0*r+t 1*s)) ![t 0*a+t 1*c,t 0*b+t 1*d]
    (fun i => by simpa [Fin.sum_univ_two] using e i)
  have l₁ : t 0*a+t 1*c = 0 := l 0
  have l₂ : t 0*b+t 1*d = 0 := l 1
  have u : t 0 = 0 := by linear_combination g*d*l₁ - g*c*l₂ - t 0*det
  have v : t 1 = 0 := by linear_combination g*a*l₂ - g*b*l₁ - t 1*det
  exact ⟨by simpa [u,v] using z,by intro j; fin_cases j; exact u; exact v⟩

theorem planar_hollow {p : Fin 2 → Row (Fin m)} (ho : HalfHollow p)
    {a b c d r s g : ℤ} (det : g*(a*d-b*c)=1)
    {x y : Row (Fin m)}
    (hx : ∀ i, x i = a*p 0 i + b*p 1 i + 2*r)
    (hy : ∀ i, y i = c*p 0 i + d*p 1 i + 2*s) : HalfHollow ![x,y] := by
  intro θ pos tot z avg
  have det' : (g:ℝ)*((a:ℝ)*d-(b:ℝ)*c)=1 := by exact_mod_cast det
  have X : ∑ i, θ i * (x i : ℝ) = 2*(z 0 : ℝ) := avg 0
  have Y : ∑ i, θ i * (y i : ℝ) = 2*(z 1 : ℝ) := avg 1
  simp only [hx,hy,Int.cast_add,Int.cast_mul,Int.cast_ofNat,mul_add,sum_add_distrib,
    mul_left_comm (θ _) (a:ℝ),mul_left_comm (θ _) (b:ℝ),
    mul_left_comm (θ _) (c:ℝ),mul_left_comm (θ _) (d:ℝ),← mul_sum,← sum_mul,
    tot,one_mul] at X Y
  apply ho θ pos tot ![g*(d*(z 0-r)-b*(z 1-s)),g*(a*(z 1-s)-c*(z 0-r))]
  intro l
  fin_cases l <;> simp
  · linear_combination (g:ℝ)*d*X - (g:ℝ)*b*Y -
      (∑ i, θ i * (p 0 i : ℝ))*det'
  · linear_combination (g:ℝ)*a*Y - (g:ℝ)*c*X -
      (∑ i, θ i * (p 1 i : ℝ))*det'

assert_kernel_only planar_move
assert_kernel_only planar_full
assert_kernel_only planar_hollow
end Zakharov.Slice
