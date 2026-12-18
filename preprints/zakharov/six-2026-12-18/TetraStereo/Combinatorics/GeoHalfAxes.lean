import TetraStereo.Combinatorics.GeoHalfAxesStack
import TetraStereo.Combinatorics.GeoHalfAxesMove
import TetraStereo.Combinatorics.GeoHalfAxesMin

/-!
# Normal form for half-integral hollow polygons

Minimize the vertical lattice width. A horizontal shear followed, if
necessary, by a reflection reduces the slope of the selected diagonal.
Even translations preserve the tested sublattice.
-/
namespace Zakharov.Slice
open Family
variable {m : ℕ}

private theorem reduce_slope (z w : ℤ) (hw : 0 < w) :
    ∃ g k : ℤ, g*g = 1 ∧ 0 ≤ 2*(g*z+k*w) ∧ 2*(g*z+k*w) ≤ w := by
  have low := Int.emod_nonneg z hw.ne'
  have hi := Int.emod_lt_of_pos z hw
  have eq : z % w + (z/w)*w = z := by rw [mul_comm (z/w),Int.emod_add_mul_ediv]
  by_cases h : 2*(z % w) ≤ w
  · refine ⟨1,-(z/w),by decide,?_⟩
    rw [one_mul,neg_mul]
    omega
  · refine ⟨-1,z/w+1,by decide,?_⟩
    rw [neg_one_mul,add_mul,one_mul]
    omega

theorem half_axes (p : Fin 2 → Row (Fin m)) (hf : Full p) (ho : HalfHollow p) :
    ∃ M : Move, M.ok ∧ (∀ q, M.apply q 2 = q 2) ∧ ∃ x y : Row (Fin m),
    (∀ i, M.twice (p 0 i) (p 1 i) 0 = x i) ∧ (∀ i, M.twice (p 0 i) (p 1 i) 1 = y i) ∧
    Full ![x,y] ∧ HalfHollow ![x,y] ∧ ∃ (o t : Fin m) (w : ℤ), 0 < w ∧
    (y o = 0 ∨ y o = 1) ∧ y t = y o + w ∧ (∀ i, y o ≤ y i ∧ y i ≤ y t) ∧
    (x o = 0 ∨ x o = 1) ∧ 0 ≤ 2*(x t-x o) ∧ 2*(x t-x o) ≤ w ∧
    (∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ i j, w ≤ a*(x j-x i)+b*(y j-y i)) := by
  obtain ⟨a,b,c,d,o,t,w,det,wp,dif,ran,lower⟩ := min_direction p hf
  let z := a*p 0 t+b*p 1 t-(a*p 0 o+b*p 1 o)
  obtain ⟨g,k,sq,low,hi⟩ := reduce_slope z w wp
  let A := g*a+k*c
  let B := g*b+k*d
  have h : g*(A*d-B*c) = 1 := by
    unfold A B
    linear_combination (g*g)*det + sq
  let r := -((A*p 0 o+B*p 1 o)/2)
  let s := -((c*p 0 o+d*p 1 o)/2)
  let x (i) := A*p 0 i + B*p 1 i + 2*r
  let y (i) := c*p 0 i + d*p 1 i + 2*s
  have hx (i) : x i = A*p 0 i + B*p 1 i + 2*r := rfl
  have hy (i) : y i = c*p 0 i + d*p 1 i + 2*s := rfl
  obtain ⟨M,ok,fixZ,xx,yy⟩ := planar_move h hx hy
  have slope : x t-x o = g*z+k*w := by
    unfold x A B z
    linear_combination k*dif
  refine ⟨M,ok,fixZ,x,y,xx,yy,planar_full hf h hx hy,planar_hollow ho h hx hy,
    o,t,w,wp,?_,?_,?_,?_,by rwa [slope],by rwa [slope],?_⟩
  · unfold y s
    omega
  · unfold y
    omega
  · intro i
    have := ran i
    unfold y
    omega
  · unfold x r
    omega
  · intro u v ne
    have nz : u*A+v*c ≠ 0 ∨ u*B+v*d ≠ 0 := by
      by_contra! e
      obtain ⟨e,f⟩ := e
      have i : u = 0 := by linear_combination g*d*e - g*c*f - u*h
      have j : v = 0 := by linear_combination g*A*f - g*B*e - v*h
      exact ne.elim (· i) (· j)
    obtain ⟨i,j,bound⟩ := lower _ _ nz
    refine ⟨i,j,le_of_le_of_eq bound ?_⟩
    unfold x y
    ring

assert_kernel_only half_axes
end Zakharov.Slice
