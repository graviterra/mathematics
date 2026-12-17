import TetraStereo.Combinatorics.GeoSliceNormTri

/-!
# Reducing the compact slice cases to finitely many parameters

In the diamond the two diagonal coordinates change by shifts of
the same parity. Normalize the first lower minimum to zero and the
second to its parity residue. The opposite outer level bounds the
spread in each diagonal coordinate by four.
-/
namespace Zakharov.Slice
open Finset
open scoped Classical
variable {n : ℕ}

theorem normalize_diamond (x y z : Row (Fin n))
    (range : ∀ i, 0 ≤ z i ∧ z i ≤ 2)
    (bot : ∃ i, z i = 0) (top : ∃ i, z i = 2)
    (mid : ∀ i, z i = 1 → shape 0 (2*x i) (2*y i))
    (pair : ∀ i j, z i = 0 → z j = 2 → shape 0 (x i+x j) (y i+y j)) :
    ∃ u v e k l : ℤ, params 0 e k l ∧ ∀ i, region 0 e k l (shift x z u i) (shift y z v i) (z i) := by
  let S := univ.filter fun i => z i = 0
  have mem (i) : i ∈ S ↔ z i = 0 := by simp [S]
  have someS : S.Nonempty := by obtain ⟨i,hi⟩ := bot; exact ⟨i,(mem i).mpr hi⟩
  obtain ⟨p,hp,minA⟩ := S.exists_min_image (fun i => x i + y i) someS
  obtain ⟨q,hq,minB⟩ := S.exists_min_image (fun i => x i - y i) someS
  have p₀ := (mem p).mp hp
  have q₀ := (mem q).mp hq
  let a := x p + y p
  let b := x q - y q
  let u := (a + b) / 2
  let v := a - u
  let e := a + b - 2*u
  let X := shift x z u
  let Y := shift y z v
  have rem : 0 ≤ e ∧ e ≤ 1 := by unfold e u; omega
  have low (i) (hi : z i = 0) : 0 ≤ X i + Y i ∧ e ≤ X i - Y i := by
    have hA := minA i ((mem i).mpr hi)
    have hB := minB i ((mem i).mpr hi)
    simp [X,Y,shift,hi,e,v,a,b]
    omega
  have ep : X p + Y p = 0 := by simp [X,Y,shift,p₀,v,a]; omega
  have eq : X q - Y q = e := by simp [X,Y,shift,q₀,e,v,b]; omega
  have opp (i j) (hi : z i = 0) (hj : z j = 2) :
      0 ≤ X i + X j + (Y i + Y j) ∧ X i + X j + (Y i + Y j) ≤ 4 ∧
      -2 ≤ X i + X j - (Y i + Y j) ∧ X i + X j - (Y i + Y j) ≤ 2 := by
    rw [show X i + X j = _ from shift_pair x z u hi hj,
      show Y i + Y j = _ from shift_pair y z v hi hj]
    exact pair i j hi hj
  obtain ⟨r,hr,maxA⟩ := S.exists_max_image (fun i => X i + Y i) someS
  obtain ⟨s,hs,maxB⟩ := S.exists_max_image (fun i => X i - Y i) someS
  let k := X r + Y r
  let l := X s - Y s - e
  have r₀ := (mem r).mp hr
  have s₀ := (mem s).mp hs
  have high (j) (hj : z j = 2) :
      0 ≤ X j+Y j ∧ X j+Y j ≤ 4-k ∧ -2-e ≤ X j-Y j ∧ X j-Y j ≤ 2-l-e := by
    have := (opp p j p₀ hj).1
    have := (opp q j q₀ hj).2.2.1
    have := (opp r j r₀ hj).2.1
    have := (opp s j s₀ hj).2.2.2
    unfold k l
    omega
  obtain ⟨w,hw⟩ := top
  have upper := high w hw
  have lowerA : 0 ≤ k := (low r r₀).1
  have lowerB : 0 ≤ l := sub_nonneg.mpr (low s s₀).2
  refine ⟨u,v,e,k,l,?_,?_⟩
  · exact ⟨rem.1,rem.2,lowerA,by omega,lowerB,by omega⟩
  · intro i
    refine ⟨(range i).1,(range i).2,fun hi => ?_,fun hi => ?_,fun hi => ?_⟩
    · simpa [shift,hi] using mid i hi
    · rw [if_pos rfl]
      refine ⟨(low i hi).1,maxA i ((mem i).mpr hi),(low i hi).2,?_⟩
      change X i - Y i ≤ l + e
      simpa [l] using maxB i ((mem i).mpr hi)
    · rw [if_pos rfl]
      exact high i hi

theorem normalize (x y z : Row (Fin n)) (t : ℤ) (ht : t = 0 ∨ t = 1 ∨ t = 2)
    (range : ∀ i, 0 ≤ z i ∧ z i ≤ 2)
    (bot : ∃ i, z i = 0) (top : ∃ i, z i = 2)
    (mid : ∀ i, z i = 1 → shape t (2*x i) (2*y i))
    (pair : ∀ i j, z i = 0 → z j = 2 → shape t (x i+x j) (y i+y j)) :
    ∃ u v e k l : ℤ, params t e k l ∧ ∀ i, region t e k l (shift x z u i) (shift y z v i) (z i) := by
  rcases ht with rfl|ht
  · exact normalize_diamond x y z range bot top mid pair
  · exact normalize_tri x y z t ht range bot top mid pair

assert_kernel_only normalize_diamond
assert_kernel_only normalize
end Zakharov.Slice
