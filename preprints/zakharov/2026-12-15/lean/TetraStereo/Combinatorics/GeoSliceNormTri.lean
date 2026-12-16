import TetraStereo.Combinatorics.GeoSliceShape

/-!
# Normalizing the two oblique triangles

The first shear places the minimum of y on the bottom at zero.
For the shear in x only the residue of the bottom minimum of tx−y
modulo t remains. A maximizing label then bounds every upper site.
-/
namespace Zakharov.Slice
open Finset
open scoped Classical
variable {n : ℕ}

theorem shift_pair (x z : Row (Fin n)) (u : ℤ) {i j : Fin n}
    (hi : z i = 0) (hj : z j = 2) :
    shift x z u i + shift x z u j = x i + x j := by
  simp [shift,hi,hj]
  ring

theorem normalize_tri (x y z : Row (Fin n)) (t : ℤ) (ht : t = 1 ∨ t = 2)
    (range : ∀ i, 0 ≤ z i ∧ z i ≤ 2)
    (bot : ∃ i, z i = 0) (top : ∃ i, z i = 2)
    (mid : ∀ i, z i = 1 → shape t (2*x i) (2*y i))
    (pair : ∀ i j, z i = 0 → z j = 2 → shape t (x i+x j) (y i+y j)) :
    ∃ u v e k l : ℤ, params t e k l ∧ ∀ i, region t e k l (shift x z u i) (shift y z v i) (z i) := by
  let S := univ.filter fun i => z i = 0
  have mem (i) : i ∈ S ↔ z i = 0 := by simp [S]
  have someS : S.Nonempty := by obtain ⟨i,hi⟩ := bot; exact ⟨i,(mem i).mpr hi⟩
  obtain ⟨p,hp,minY⟩ := S.exists_min_image y someS
  obtain ⟨q,hq,minA⟩ := S.exists_min_image (fun i => t*x i - y i) someS
  have p₀ := (mem p).mp hp
  have q₀ := (mem q).mp hq
  have nz : t ≠ 0 := by omega
  let v := y p
  let a := t*x q - y q + v
  let u := a / t
  let e := a - t * u
  let X := shift x z u
  let Y := shift y z v
  have rem : 0 ≤ e ∧ e < t := by
    have eq : e = a % t := (Int.emod_def _ _).symm
    rw [eq]
    exact ⟨Int.emod_nonneg _ nz,Int.emod_lt_of_pos _ (by omega)⟩
  have low (i) (hi : z i = 0) : 0 ≤ Y i ∧ e ≤ t*X i - Y i := by
    have lm := minY i ((mem i).mpr hi)
    have am := minA i ((mem i).mpr hi)
    simp [X,Y,shift,hi,e,a,v]
    constructor <;> linarith
  have ep : Y p = 0 := by simp [Y,shift,p₀,v]
  have eq : t*X q - Y q = e := by
    simp [X,Y,shift,q₀,e,a]
    ring
  have opp (i j) (hi : z i = 0) (hj : z j = 2) :
      0 ≤ Y i + Y j ∧ -2 ≤ t*X i - Y i + (t*X j - Y j) ∧
      t*X i + Y i + (t*X j + Y j) ≤ 2+2*t := by
    have h : shape t (X i + X j) (Y i + Y j) := by
      rw [show X i + X j = _ from shift_pair x z u hi hj,
        show Y i + Y j = _ from shift_pair y z v hi hj]
      exact pair i j hi hj
    simp only [shape,if_neg nz] at h
    exact ⟨h.1,by linarith [h.2.1],by linarith [h.2.2]⟩
  obtain ⟨r,hr,maxA⟩ := S.exists_max_image (fun i => t*X i + Y i) someS
  let k := t*X r + Y r
  have r₀ := (mem r).mp hr
  have high (j) (hj : z j = 2) :
      0 ≤ Y j ∧ -2-e ≤ t*X j-Y j ∧ t*X j+Y j ≤ 2+2*t-k := by
    have iy := (opp p j p₀ hj).1
    have ia := (opp q j q₀ hj).2.1
    have ib := (opp r j r₀ hj).2.2
    unfold k
    omega
  obtain ⟨s,hs⟩ := top
  have upper := high s hs
  have lower := low r r₀
  refine ⟨u,v,e,k,0,?_,?_⟩
  · simp only [params,if_neg nz]
    exact ⟨ht,rem.1,rem.2,by unfold k; omega,by omega,trivial⟩
  · intro i
    refine ⟨(range i).1,(range i).2,fun hi => ?_,fun hi => ?_,fun hi => ?_⟩
    · simpa [shift,hi] using mid i hi
    · rw [if_neg nz]
      exact ⟨(low i hi).1,(low i hi).2,maxA i ((mem i).mpr hi)⟩
    · rw [if_neg nz]
      exact high i hi

assert_kernel_only normalize_tri
end Zakharov.Slice
