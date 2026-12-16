import TetraStereo.Combinatorics.GeoSliceReduction

/-! # A minimum width direction in a planar integer array -/

namespace Zakharov.Slice
open Finset Family
open scoped Classical
variable {m : ℕ}

private theorem extrema [Nonempty (Fin m)] (z : Row (Fin m)) :
    ∃ o t, ∀ i, z o ≤ z i ∧ z i ≤ z t := by
  obtain ⟨o,_,lo⟩ := univ.exists_min_image z univ_nonempty
  obtain ⟨t,_,hi⟩ := univ.exists_max_image z univ_nonempty
  exact ⟨o,t,fun i => ⟨lo i (mem_univ i),hi i (mem_univ i)⟩⟩

theorem min_direction (p : Fin 2 → Row (Fin m)) (hf : Full p) :
    ∃ (a b c d : ℤ) (o t : Fin m) (w : ℤ),
    a*d - b*c = 1 ∧ 0 < w ∧
    c*p 0 t + d*p 1 t - (c*p 0 o + d*p 1 o) = w ∧
    (∀ i, c*p 0 o + d*p 1 o ≤ c*p 0 i + d*p 1 i ∧
      c*p 0 i + d*p 1 i ≤ c*p 0 t + d*p 1 t) ∧
    (∀ u v : ℤ, u ≠ 0 ∨ v ≠ 0 → ∃ i j, w ≤ u*(p 0 j-p 0 i)+v*(p 1 j-p 1 i)) := by
  haveI : Nonempty (Fin m) := by
    by_contra h
    exact one_ne_zero (hf 1 0 (fun i => (h ⟨i⟩).elim)).1
  let z (u v : ℤ) (i) := u*p 0 i + v*p 1 i
  let Q (n : ℕ) := ∃ (a b c d : ℤ) (o t : Fin m), a*d-b*c = 1 ∧
    z c d t - z c d o = n ∧ (∀ i, z c d o ≤ z c d i ∧ z c d i ≤ z c d t)
  have feasible : ∃ n, Q n := by
    obtain ⟨o,t,ran⟩ := extrema (z 0 1)
    exact ⟨(z 0 1 t - z 0 1 o).toNat,1,0,0,1,o,t,by decide,
      (Int.toNat_of_nonneg (sub_nonneg.mpr (ran t).1)).symm,ran⟩
  let w : ℤ := Nat.find feasible
  obtain ⟨a,b,c,d,o,t,det,dif,ran⟩ := Nat.find_spec feasible
  have pos : 0 < w := by
    by_contra! hw
    have eq (i) : -(z c d o) + (c*p 0 i + d*p 1 i) = 0 := by
      change -(z c d o) + z c d i = 0
      have := ran i
      change z c d t - z c d o = w at dif
      omega
    have h := (hf (-z c d o) ![c,d] (fun i => by simpa [Fin.sum_univ_two] using eq i)).2
    have hc : c = 0 := h 0
    have hd : d = 0 := h 1
    simp [hc,hd] at det
  refine ⟨a,b,c,d,o,t,w,det,pos,dif,ran,?_⟩
  intro u v nz
  obtain ⟨A,B,U,V,g,h,e,f,ge⟩ := Plane.prim (x:=2*u) (y:=2*v) (by omega)
    (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨i,j,r⟩ := extrema (z U V)
  have nn := sub_nonneg.mpr (r j).1
  have low : w ≤ z U V j - z U V i := by
    have q : Q (z U V j - z U V i).toNat :=
      ⟨B,-A,U,V,i,j,by linear_combination h,(Int.toNat_of_nonneg nn).symm,r⟩
    have hh := Nat.find_min' feasible q
    unfold w
    omega
  refine ⟨i,j,?_⟩
  have high : 2 * (z U V j - z U V i) ≤
      2 * (u*(p 0 j-p 0 i)+v*(p 1 j-p 1 i)) := by
    apply le_of_le_of_eq (mul_le_mul_of_nonneg_right ge nn)
    unfold z
    linear_combination (p 0 i - p 0 j)*e + (p 1 i - p 1 j)*f
  omega

assert_kernel_only min_direction
end Zakharov.Slice
