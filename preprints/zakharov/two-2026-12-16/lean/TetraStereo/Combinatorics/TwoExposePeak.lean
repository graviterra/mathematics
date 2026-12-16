import Mathlib.Algebra.BigOperators.Field
import TetraStereo.Combinatorics.WidePatches

/-! # Maximal supports rule out positive dependence of two outside markers

Subtract the integral site z from each label. A signed dependence which is
nonnegative off the support and positive somewhere outside can be changed
to a larger positive representation of the same z.
-/

namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F B D : Finset (Fin n)}
  {z r s : Fin 5 → ℤ}

theorem no_escape (peak : Peak b F) (hz : Represents b F z)
    (w : Fin n → ℝ) (nn : ∀ i ∉ F, 0 ≤ w i) (exit : ∃ i ∉ F, 0 < w i)
    (bal : ∀ j, ∑ i, w i * ((b j i : ℝ) - z j) = 0) : False := by
  obtain ⟨θ,pos,mem,mass,eq⟩ := hz
  obtain ⟨k,hk,hkw⟩ := exit
  obtain ⟨t,_,hi⟩ := univ.exists_max_image (fun i => -w i / θ i) ⟨k,mem_univ _⟩
  let C := -w t / θ t + 1
  let u (i) := w i + C * θ i
  have inside (i) (h : i ∈ F) : 0 < u i := by
    have hp := (mem i).mp h
    have hl := (div_le_iff₀ hp).mp (hi i (mem_univ i))
    dsimp [u,C]
    linarith
  have outside (i) (h : i ∉ F) : u i = w i := by
    have h0 := le_antisymm (le_of_not_gt (mt (mem i).mpr h)) (pos i)
    simp [u,h0]
  have nnu (i) : 0 ≤ u i := by
    by_cases h : i ∈ F
    · exact (inside i h).le
    · rw [outside i h]
      exact nn i h
  have posk : 0 < u k := (outside k hk).symm ▸ hkw
  have total : 0 < ∑ i, u i :=
    sum_pos' (fun i _ => nnu i) ⟨k,mem_univ _,posk⟩
  let G := univ.filter fun i => 0 < u i
  have inc : F ⊆ G := fun i h => mem_filter.mpr ⟨mem_univ _,inside i h⟩
  have hk' : k ∈ G := mem_filter.mpr ⟨mem_univ _,posk⟩
  apply hk
  suffices G = F by rwa [←this]
  apply peak.2 G inc
  refine ⟨z,fun i => u i / ∑ j, u j, fun i => div_nonneg (nnu i) total.le,?_,?_,?_⟩
  · intro i
    simp [G,div_pos_iff_of_pos_right total]
  · rw [←sum_div,div_self total.ne']
  · intro j
    have hθ : ∑ i, θ i * ((b j i : ℝ) - z j) = 0 := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,mass,eq,one_mul,sub_self]
    have hu : ∑ i, u i * ((b j i : ℝ) - z j) = 0 := by
      simp only [u,add_mul,mul_assoc,sum_add_distrib,←mul_sum,bal,hθ,mul_zero,add_zero]
    simp only [mul_sub,sum_sub_distrib,←sum_mul,sub_eq_zero] at hu
    simp only [div_mul_eq_mul_div,←sum_div,hu]
    exact mul_div_cancel_left₀ _ total.ne'

def offset (x z : Fin 5 → ℤ) : Fin 5 → ℚ := fun j => (x j : ℚ) - z j

def flatGen (b : Fin 5 → Row (Fin n)) (F : Finset (Fin n)) (z : Fin 5 → ℤ) (i : Fin n) :=
  if i ∈ F then offset (fun j => b j i) z else 0

theorem outside_offset (peak : Peak b F) (hz : Represents b F z) (hr : Represents b B r)
    (hs : Represents b D s) (hd : ¬ D ⊆ F) (t : ℚ) (ht : 0 ≤ t) :
    t • offset r z + offset s z ∉ Submodule.span ℚ (Set.range (flatGen b F z)) := by
  intro hin
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hin
  let u (i) : ℝ := if i ∈ F then (a i : ℝ) else 0
  have eq (j) : ∑ i, u i * ((b j i : ℝ) - z j) =
      (t : ℝ) * ((r j : ℝ) - z j) + ((s j : ℝ) - z j) := by
    have hq : ∑ i, (if i ∈ F then a i else 0) * ((b j i : ℚ) - z j) =
        t * ((r j : ℚ) - z j) + ((s j : ℚ) - z j) := by
      simpa [flatGen,offset,sum_apply,ite_apply,ite_mul,mul_ite] using congrFun ha j
    simpa [u] using congrArg (fun v : ℚ => (v : ℝ)) hq
  obtain ⟨φ,pφ,_,mφ,eφ⟩ := hr
  obtain ⟨ψ,pψ,mem,mψ,eψ⟩ := hs
  let w (i) := (t : ℝ) * φ i + ψ i - u i
  have nn (i) := mul_nonneg (show (0:ℝ) ≤ t by exact_mod_cast ht) (pφ i)
  refine no_escape peak hz w ?_ ?_ ?_
  · intro i hi
    simpa [w,u,hi] using add_nonneg (nn i) (pψ i)
  · obtain ⟨i,hD,hF⟩ := Set.not_subset.mp hd
    change i ∉ F at hF
    exact ⟨i,hF,by simpa [w,u,hF] using add_pos_of_nonneg_of_pos (nn i) ((mem i).mp hD)⟩
  · intro j
    have hφ : ∑ i, φ i * ((b j i : ℝ) - z j) = (r j : ℝ) - z j := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,mφ,eφ,one_mul]
    have hψ : ∑ i, ψ i * ((b j i : ℝ) - z j) = (s j : ℝ) - z j := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,mψ,eψ,one_mul]
    simp only [w,sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,←mul_sum,
      eq,hφ,hψ,sub_self]

assert_kernel_only no_escape
assert_kernel_only outside_offset
end Zakharov.Lattice
