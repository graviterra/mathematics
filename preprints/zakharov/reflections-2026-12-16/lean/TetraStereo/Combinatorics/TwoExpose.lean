import Mathlib.LinearAlgebra.Dual.Lemmas
import TetraStereo.Combinatorics.TwoExposePeak

/-! # An integral affine reading separating two markers from a maximal support

Work modulo the span of the differences from the integral site z. The
first marker has a reading of one. If the second reading is nonpositive,
the corresponding difference of the two markers still lies outside the
span. A second linear reading corrects the value at the second marker.
-/

namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F B D : Finset (Fin n)}
  {z r s : Fin 5 → ℤ}

private theorem read_one {W : Subspace ℚ (Fin 5 → ℚ)} {x : Fin 5 → ℚ}
    (hx : x ∉ W) : ∃ f ∈ W.dualAnnihilator, f x = 1 := by
  rw [←Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hx
  push_neg at hx
  obtain ⟨f,hf,h⟩ := hx
  refine ⟨(f x)⁻¹ • f, W.dualAnnihilator.smul_mem _ hf,?_⟩
  simp [h]

private theorem read_both {W : Subspace ℚ (Fin 5 → ℚ)} {x y : Fin 5 → ℚ}
    (hx : x ∉ W) (hy : ∀ t : ℚ, 0 ≤ t → t • x + y ∉ W) :
    ∃ f ∈ W.dualAnnihilator, 0 < f x ∧ 0 < f y := by
  obtain ⟨f,hf,fx⟩ := read_one hx
  by_cases pos : 0 < f y
  · exact ⟨f,hf,fx.symm ▸ zero_lt_one,pos⟩
  obtain ⟨g,hg,gv⟩ := read_one (hy (-f y) (neg_nonneg.mpr (le_of_not_gt pos)))
  rw [map_add,map_smul,smul_eq_mul] at gv
  let h := g - g x • f
  have hh : h ∈ W.dualAnnihilator := W.dualAnnihilator.sub_mem hg
    (W.dualAnnihilator.smul_mem _ hf)
  have hx0 : h x = 0 := by simp [h,fx]
  have hy1 : h y = 1 := by
    simp only [h,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    linear_combination gv
  refine ⟨f + (1 - f y) • h,W.dualAnnihilator.add_mem hf
    (W.dualAnnihilator.smul_mem _ hh),?_,?_⟩
  · simp [hx0,fx]
  · simp [hy1]

private theorem integral_read (f : Module.Dual ℚ (Fin 5 → ℚ)) (z : Fin 5 → ℤ) :
    ∃ (a : ℤ) (u : Fin 5 → ℤ) (m : ℚ), 0 < m ∧
      ∀ x : Fin 5 → ℤ, ((a + ∑ j, u j * x j : ℤ) : ℚ) = m * f (offset x z) := by
  let e (j : Fin 5) (l : Fin 5) : ℚ := if l = j then 1 else 0
  let c (j) := f (e j)
  have decomp (x : Fin 5 → ℚ) : f x = ∑ j, c j * x j := by
    have eq : ∑ j, x j • e j = x := by
      funext l
      simp [e,sum_apply]
    calc
      f x = f (∑ j, x j • e j) := congrArg f eq.symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,c,mul_comm]
  let m := ∏ j, (c j).den
  have hm : 0 < m := prod_pos fun _ _ => Rat.den_pos _
  have coeff (j) : ∃ v : ℤ, (v : ℚ) = m * c j := by
    obtain ⟨t,ht⟩ := dvd_prod_of_mem (fun k => (c k).den) (mem_univ j)
    refine ⟨(t : ℤ) * (c j).num,?_⟩
    change m = _ at ht
    rw [ht,Nat.cast_mul,mul_comm ((c j).den : ℚ),mul_assoc,Rat.den_mul_eq_num,
      Int.cast_mul,Int.cast_natCast]
  choose u hu using coeff
  refine ⟨-∑ j, u j * z j,u,m,by exact_mod_cast hm,fun x => ?_⟩
  rw [decomp]
  simp only [Int.cast_add,Int.cast_neg,Int.cast_sum,Int.cast_mul,hu,offset,
    mul_sub,sum_sub_distrib,mul_sum,mul_assoc]
  ring

theorem expose (peak : Peak b F) (hz : Represents b F z)
    (hr : Represents b B r) (hs : Represents b D s) (hb : ¬ B ⊆ F) (hd : ¬ D ⊆ F) :
    ∃ (a : ℤ) (u : Fin 5 → ℤ), (∀ i ∈ F, a + ∑ j, u j * b j i = 0) ∧
      0 < a + ∑ j, u j * r j ∧ 0 < a + ∑ j, u j * s j := by
  let W := Submodule.span ℚ (Set.range (flatGen b F z))
  have hx : offset r z ∉ W := by
    simpa [W] using outside_offset peak hz hs hr hb 0 le_rfl
  obtain ⟨f,hf,hfr,hfs⟩ := read_both hx (outside_offset peak hz hr hs hd)
  obtain ⟨a,u,m,hm,eq⟩ := integral_read f z
  refine ⟨a,u,?_,?_,?_⟩
  · intro i hi
    have hW : offset (fun j => b j i) z ∈ W :=
      Submodule.subset_span ⟨i,by simp [flatGen,hi]⟩
    have h := eq (fun j => b j i)
    rw [(Submodule.mem_dualAnnihilator f).mp hf _ hW,mul_zero] at h
    exact_mod_cast h
  · exact_mod_cast (eq r).symm ▸ mul_pos hm hfr
  · exact_mod_cast (eq s).symm ▸ mul_pos hm hfs

/-- A vanishing reading descends to any positive representation inside the flat. -/
theorem expose_value (rep : Represents b B r) (inc : B ⊆ F) {a : ℤ} {u : Fin 5 → ℤ}
    (h : ∀ i ∈ F, a + ∑ j, u j * b j i = 0) :
    a + ∑ j, u j * r j = 0 := by
  obtain ⟨θ,nn,mem,mass,eq⟩ := rep
  have hz : ∑ i, θ i * ((a : ℝ) + ∑ j, (u j : ℝ) * b j i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ B
    · have hh : (a : ℝ) + ∑ j, (u j : ℝ) * b j i = 0 := by exact_mod_cast h i (inc hi)
      rw [hh,mul_zero]
    · rw [le_antisymm (le_of_not_gt (mt (mem i).mpr hi)) (nn i),zero_mul]
  simp only [mul_add,sum_add_distrib,←sum_mul,mass,one_mul,mul_sum] at hz
  rw [sum_comm] at hz
  simp only [mul_left_comm (θ _),←mul_sum,eq] at hz
  exact_mod_cast hz

assert_kernel_only expose
assert_kernel_only expose_value
#print axioms Zakharov.Lattice.expose
end Zakharov.Lattice
