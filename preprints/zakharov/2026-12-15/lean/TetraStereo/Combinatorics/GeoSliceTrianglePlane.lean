import TetraStereo.Combinatorics.GeoSolid

/-!
# Projection into the doubled standard triangle

Full affine dimension ensures that the average of any strictly
positive weights misses each of the three sides. The two-dimensional
projection is therefore hollow.
-/
namespace Zakharov.Slice
open Family Finset
open scoped Classical
variable {n : ℕ} {b : Fin 3 → Row (Fin n)} {x y z : Row (Fin n)}

theorem doubled_hollow (x y : Row (Fin n)) (hf : Full ![x,y])
    (inside : ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + y i ≤ 2) :
    HollowImage ![x,y] := by
  intro θ pos total p avg
  have positive (r : Row (Fin n)) (hn : ∀ i, 0 ≤ r i) (nz : ¬ ∀ i, r i = 0) :
      0 < ∑ i, θ i * (r i : ℝ) := by
    push_neg at nz
    obtain ⟨i,hi⟩ := nz
    refine sum_pos' (fun i _ => mul_nonneg (pos i).le (by exact_mod_cast hn i))
      ⟨i,mem_univ _,mul_pos (pos i) ?_⟩
    exact_mod_cast lt_of_le_of_ne (hn i) (Ne.symm hi)
  have hx := positive x (fun i => (inside i).1) (by
    intro h
    have e := (hf 0 ![1,0] (fun i => by simp [Fin.sum_univ_two,h])).2 0
    contradiction)
  have hy := positive y (fun i => (inside i).2.1) (by
    intro h
    have e := (hf 0 ![0,1] (fun i => by simp [Fin.sum_univ_two,h])).2 1
    contradiction)
  have ht := positive (fun i => 2 - (x i + y i))
    (fun i => sub_nonneg.mpr (inside i).2.2) (by
      intro h
      have e := (hf 2 ![-1,-1] (fun i => by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination h i)).1
      contradiction)
  have ax : ∑ i, θ i * (x i : ℝ) = p 0 := avg 0
  have ay : ∑ i, θ i * (y i : ℝ) = p 1 := avg 1
  simp only [Int.cast_sub,Int.cast_add,Int.cast_ofNat,mul_sub,mul_add,
    sum_sub_distrib,sum_add_distrib,← sum_mul,total,ax,ay] at ht
  rw [ax] at hx
  rw [ay] at hy
  have h1 : 0 < p 0 := by exact_mod_cast hx
  have h2 : 0 < p 1 := by exact_mod_cast hy
  have h3 : p 0 + p 1 < 2 := by simpa using (show p 0 + p 1 < 2 by
    exact_mod_cast (show (p 0 : ℝ) + p 1 < 2 by linarith))
  omega

def shift (x z : Row (Fin n)) (u : ℤ) : Row (Fin n) :=
  fun i => x i + u * (z i - 1)

theorem shifted_project (hf : Full ![x,y,z])
    (ha : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ,
      ∀ i, ![x,y,z] j i = c + ∑ l, a l * b l i)
    (u v : ℤ)
    (inside : ∀ i, 0 ≤ shift x z u i ∧ 0 ≤ shift y z v i ∧
      shift x z u i + shift y z v i ≤ 2) : Projects b := by
  have free : Full ![shift x z u,shift y z v] := by
    intro c a he
    let h := a 0 * u + a 1 * v
    have rel : ∀ i, c-h + ∑ l, ![a 0,a 1,h] l * ![x,y,z] l i = 0 := by
      intro i
      have e := he i
      simp [Fin.sum_univ_succ,h,shift] at e ⊢
      linear_combination e
    obtain ⟨hc,ht⟩ := hf _ _ rel
    have z₀ : a 0 = 0 := ht 0
    have z₁ : a 1 = 0 := ht 1
    exact ⟨by simpa [h,z₀,z₁] using hc,by intro l; fin_cases l; exact z₀; exact z₁⟩
  refine ⟨_,free,doubled_hollow _ _ free inside,?_⟩
  have aff (j : Fin 3) (w : ℤ) : ∃ c : ℤ, ∃ a : Fin 3 → ℤ,
      ∀ i, shift (![x,y,z] j) z w i = c + ∑ l, a l * b l i := by
    obtain ⟨c,a,ea⟩ := ha j
    obtain ⟨d,t,et⟩ := ha 2
    change ∀ i, z i = d + ∑ l, t l * b l i at et
    refine ⟨c + w * (d-1),fun l => a l + w * t l,fun i => ?_⟩
    unfold shift
    rw [ea i,et i]
    simp only [add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    ring
  intro j
  fin_cases j
  · exact aff 0 u
  · exact aff 1 v

assert_kernel_only doubled_hollow
assert_kernel_only shifted_project
end Zakharov.Slice
