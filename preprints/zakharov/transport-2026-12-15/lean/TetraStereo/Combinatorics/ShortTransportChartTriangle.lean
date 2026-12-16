import TetraStereo.Combinatorics.ShortTransportChartNormalize

/-!
# A large side of a short plane projection

The ordinary plane upper bound counts all three sides. Here we keep
the actual projection, permuting the corners so a sufficiently populated
side is the zero level of the first coordinate.
-/
namespace Zakharov.Transport
open Last Family Family.Plane Finset
open scoped Classical

variable {p n : ℕ} [Fact p.Prime] {X : Fin n → Fin 5 → ZMod p}
  {A : Matrix (Fin (2+1)) (Fin n) ℤ}

private theorem wide (hp : 2^1048576 < p) (hn : 2 * L 4 < n)
    (hx : EmptySimplexPacking.Hollow p X) (hr : Root X A)
    {b : Fin 2 → Row (Fin n)} (hf : Full b)
    (hm : ∀ l, (fun i => (b l i : ℚ)) ∈ integralRows A) : Wide (b 0) (b 1) := by
  intro a c nz v w hv
  let r (i) := a*b 0 i + c*b 1 i
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, r i ≠ r j := by
    by_contra! same
    have bad := (hf (-(r i)) ![a,c] fun j => by
      rw [same j]
      simp only [r,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_cancel]).2
    exact nz.elim (fun h => h (bad 0)) (fun h => h (bad 1))
  have inA : (fun i => (r i : ℚ)) ∈ integralRows A := by
    simpa [r,Pi.smul_def,Pi.add_def] using (integralRows A).add_mem
      ((integralRows A).smul_mem (a:ℚ) (hm 0)) ((integralRows A).smul_mem (c:ℚ) (hm 1))
  rw [← four hp] at hn
  apply hn.not_ge
  apply two_levels_prime hx hr.1 (small_cost_prime hp (by decide)) hr.2.2 inA hj
  intro l
  change ∀ l, r l = v ∨ r l = w at hv
  have := hv i
  have := hv j
  have := hv l
  omega

private theorem transform (ha : Short.Rows 126 A)
    {x y z : Row (Fin n)} (hx : (fun i => (x i : ℚ)) ∈ integralRows A)
    (hy : (fun i => (y i : ℚ)) ∈ integralRows A) (hz : Form x y z) :
    (fun i => (z i : ℚ)) ∈ integralRows A := by
  obtain ⟨a,b,c,h⟩ := hz
  have one : (fun _ : Fin n => (1 : ℚ)) ∈ integralRows A :=
    Submodule.subset_span ⟨0,by funext i; simp [Matrix.row,ha.one]⟩
  simpa [h,Pi.smul_def,Pi.add_def] using (integralRows A).add_mem
    ((integralRows A).add_mem ((integralRows A).smul_mem (a:ℚ) hx)
      ((integralRows A).smul_mem (b:ℚ) hy)) ((integralRows A).smul_mem (c:ℚ) one)

private theorem plane (hp : 2^1048576 < p) (hn : Link.base < n)
    (hx : EmptySimplexPacking.Hollow p X) (hr : Root X A) :
    ∃ x y, (Short.affine X x ∧ Short.affine X y ∧ Short.affine X (fun i => 2 - x i - y i)) ∧ Triangle x y ∧ ∀ u v, pop x y u v ≤ 9 := by
  have big : 42 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have many : 2 * L 4 < n := lt_of_le_of_lt (le_max_right _ _) hn
  have lim := small_cost_prime hp (show 2 ≤ 6 by decide)
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨k,hk,b,full,ho,hm,gen⟩ := saturated_projection o hr.1 hr.2.1
  have hi : 2 ≤ k := by
    by_contra! low
    obtain ⟨l,i,j,ne,vals⟩ := hollow_line o (by omega) ho
    rw [← four hp] at many
    exact many.not_ge (two_levels_prime hx hr.1 lim hr.2.2 (hm l) ne vals)
  obtain rfl : k = 2 := by omega
  have fiber (S : Finset (Fin n)) (z : Fin 2 → ℤ)
      (hz : ∀ i ∈ S, ∀ l, b l i = z l) : S.card ≤ 9 := by
    rw [← three hp]
    exact count_fiber (d:=3) hx hr.1 lim hr.2.2 gen S z hz
  have count : 4 < #(univ.image fun i l => b l i) := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ 9 fun z _ =>
      fiber _ z fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    omega
  obtain ⟨x,y,fr,tri,_⟩ := classify b ho count (wide hp many hx hr full hm)
  have tx := transform hr.1 (hm 0) (hm 1) fr.uform
  have ty := transform hr.1 (hm 0) (hm 1) fr.vform
  have tz := transform (z:=fun i => 2 - x i - y i) hr.1 tx ty
    ⟨-1,-1,2,fun i => by ring⟩
  refine ⟨x,y,⟨saturated_affine_prime hr.1 lim hr.2.2 tx,
    saturated_affine_prime hr.1 lim hr.2.2 ty,saturated_affine_prime hr.1 lim hr.2.2 tz⟩,tri,?_⟩
  intro u v
  obtain ⟨a,c,r,eq⟩ := fr.xform
  obtain ⟨w,g,s,eq'⟩ := fr.yform
  apply fiber _ ![a*u+c*v+r,w*u+g*v+s]
  intro i hi l
  obtain ⟨hxi,hyi⟩ := (mem_filter.mp hi).2
  fin_cases l
  · change b 0 i = a*u+c*v+r
    rw [eq,hxi,hyi]
  · change b 1 i = w*u+g*v+s
    rw [eq',hxi,hyi]

theorem large_side (hp : 2^1048576 < p) (hn : Link.base < n)
    (hx : EmptySimplexPacking.Hollow p X) (hr : Root X A) :
    ∃ r s, Short.affine X r ∧ Short.affine X s ∧ Triangle r s ∧
      2*n ≤ 3 * #(univ.filter fun i => r i = 0) + 27 := by
  obtain ⟨x,y,⟨hX,hY,hZ⟩,tri,pop_le⟩ := plane hp hn hx hr
  let z i := 2 - x i - y i
  have ma : pop x y 0 2 + pop x y 2 0 + pop x y 1 1 =
      (univ.filter fun i => z i = 0).card :=
    side_total (fun i => by have := tri.1 i; unfold z; omega) (by decide)
  have mb : pop x y 0 0 + pop x y 0 2 + pop x y 0 1 =
      (univ.filter fun i => x i=0).card :=
    side_total (fun i => by have := tri.1 i; omega) (by decide)
  have mc : pop x y 0 0 + pop x y 2 0 + pop x y 1 0 =
      (univ.filter fun i => y i=0).card :=
    side_total (fun i => by have := tri.1 i; omega) (by decide)
  by_cases b : 2*n ≤ 3 * #(univ.filter fun i => x i = 0) + 27
  · exact ⟨x,y,hX,hY,tri,b⟩
  obtain ⟨i,ix,iy⟩ := tri.2.1
  obtain ⟨j,jx,jy⟩ := tri.2.2.1
  obtain ⟨l,lx,ly⟩ := tri.2.2.2
  by_cases c : 2*n ≤ 3 * #(univ.filter fun i => y i = 0) + 27
  · refine ⟨y,x,hY,hX,⟨fun t => ?_,⟨i,iy,ix⟩,⟨l,ly,lx⟩,⟨j,jy,jx⟩⟩,c⟩
    have := tri.1 t
    omega
  refine ⟨z,x,hZ,hX,⟨fun t => ?_,⟨l,by simp [z,lx,ly],lx⟩,⟨i,by simp [z,ix,iy],ix⟩,
    ⟨j,by simp [z,jx,jy],jx⟩⟩,?_⟩
  · have := tri.1 t
    unfold z
    omega
  · have := pop_le 1 0
    have := pop_le 0 1
    have := pop_le 1 1
    have := tri.total
    omega

assert_kernel_only large_side
end Zakharov.Transport
