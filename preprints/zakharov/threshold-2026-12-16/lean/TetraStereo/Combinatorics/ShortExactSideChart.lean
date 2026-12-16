import TetraStereo.Combinatorics.ShortExactCapsPlane
import TetraStereo.Combinatorics.ShortExactSideCap

/-!
# Retaining a doubled triangle on the four-dimensional side

When a planar terminal root has at least nineteen labels, neither
two levels nor four sites suffice. Keep the two triangle coordinates
and two free coordinates. Appending a zero makes the same chart
available to the spatial midpoint test.
-/
namespace Zakharov.Transport
open Finset Last Family Family.Plane
variable {n t q : ℕ} [Fact q.Prime]

def sheet (x y : Row (Fin n)) (i : Fin n) : Ten.Point := ![x i,y i,0]

theorem sheet_pop (x y : Row (Fin n)) (a b : ℤ) :
    Cover.pop (sheet x y) ![a,b,0] = pop x y a b := by
  unfold Cover.pop pop
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · exact fun h => ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨h,g⟩
    simp [sheet,h,g]

theorem sheet_hollow (hq : 2^1048576 < q) {Y : Fin n → Fin 4 → ZMod q}
    (hy : EmptySimplexPacking.Hollow q Y) {x y : Row (Fin n)} (tri : Triangle x y)
    (hx : Short.affine Y x) (hf : Short.affine Y y) :
    ∃ Z : Fin n → Fin 2 → ZMod q,
      EmptySimplexPacking.Hollow q (Plane.point (reduce q (sheet x y)) Z) := by
  let B (i : Fin n) : Fin 2 → ℤ := ![x i,y i]
  have nz : (2:ZMod q) ≠ 0 := by
    have hlarge := Last.large hq
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < q from hlarge))
      ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h))
  have aff (j) : Short.affine Y (fun i => B i j) := by
    fin_cases j
    · exact hx
    · exact hf
  obtain ⟨Z,hz,_⟩ := exact_chart (t:=2) (d:=2) Y (fun j i => (B i j : ZMod q))
    aff (triangle_free (B:=B) nz tri)
  have hh := Carries.hollow (f:=Function.Embedding.refl _) hz hy
  refine ⟨Z,fun g hg => hh g ?_⟩
  funext j
  cases j using Fin.addCases (m:=2) (n:=2) with
  | left k =>
    fin_cases k
    · simpa [sum_apply,B,Plane.point,reduce,sheet] using congrFun hg (Fin.castAdd 2 (0 : Fin 3))
    · simpa [sum_apply,B,Plane.point,reduce,sheet] using congrFun hg (Fin.castAdd 2 (1 : Fin 3))
  | right k => simpa only [sum_apply,Plane.point,Fin.append_right,Pi.zero_apply] using congrFun hg (Fin.natAdd 3 k)

theorem side_triangle (hq : 2^1048576 < q) (big : 19 ≤ n) {Y : Fin n → Fin 4 → ZMod q}
    (hy : EmptySimplexPacking.Hollow q Y) {A : Matrix (Fin (t+1)) (Fin n) ℤ}
    (hr : Root Y A) (low : t ≤ 2) :
    ∃ x y, Triangle x y ∧ (∀ a b, pop x y a b ≤ 4) ∧ ∃ Z : Fin n → Fin 2 → ZMod q,
      EmptySimplexPacking.Hollow q (Plane.point (reduce q (sheet x y)) Z) := by
  have lim := small_cost_prime hq (show t ≤ 6 by clear hq; omega)
  have many : 2 * weak q 3 < n := by rw [three hq]; clear hq; omega
  have h₂ := two (p:=q)
  let o : Fin n := ⟨0,by clear hq; omega⟩
  obtain ⟨k,hk,b,full,ho,hm,gen⟩ := saturated_projection o hr.1 hr.2.1
  have hi : 2 ≤ k := by
    by_contra! small
    obtain ⟨l,i,j,ne,vals⟩ := hollow_line o (by clear hq; omega) ho
    exact many.not_ge (two_levels_prime hy hr.1 lim hr.2.2 (hm l) ne vals)
  obtain rfl : t = 2 := by clear hq; omega
  obtain rfl : k = 2 := by clear hq; omega
  have fiber (S : Finset (Fin n)) (z : Fin 2 → ℤ)
      (hz : ∀ i ∈ S, ∀ l, b l i = z l) : S.card ≤ 4 := by
    rw [← h₂]
    exact count_fiber (d:=2) hy hr.1 lim hr.2.2 gen S z hz
  have count : 4 < #(univ.image fun i l => b l i) := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ 4 fun z _ =>
      fiber _ z fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    clear hq
    omega
  obtain ⟨x,y,fr,tri,_⟩ := classify b ho count (chart_wide_prime hy hr.1 lim hr.2.2 many full hm)
  refine ⟨x,y,tri,?_,sheet_hollow hq hy tri
    (saturated_affine_prime hr.1 lim hr.2.2 (chart_form_mem hr.1 (hm 0) (hm 1) fr.uform))
    (saturated_affine_prime hr.1 lim hr.2.2 (chart_form_mem hr.1 (hm 0) (hm 1) fr.vform))⟩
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

assert_kernel_only sheet_pop
assert_kernel_only sheet_hollow
assert_kernel_only side_triangle
end Zakharov.Transport
