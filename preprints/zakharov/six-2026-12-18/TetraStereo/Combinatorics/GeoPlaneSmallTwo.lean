import TetraStereo.Combinatorics.GeoPlaneSmall

/-!
# Exact planar size

With five labels the planar projection must fill a side of the double
triangle. This would be a recurring three-point line.
-/
namespace Zakharov
open Filter Finset Family Family.Plane
open scoped Classical
variable {n : ℕ}

private theorem no_side {f : Family 2 n} (B : Base f 2) {x y : Fin n → ℤ}
    (hx : ∀ l, Form x y (B.b l))
    {i j k : Fin n} (hi : x i = 0) (hi' : y i = 0)
    (hj : x j = 1) (hj' : y j = 0) (hk : x k = 2) (hk' : y k = 0) : False := by
  let S : Finset (Fin n) := {i,j,k}
  have fy (z : Fin n) (hz : z ∈ S) : y z = 0 := by
    simp [S] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have size : S.card = 3 := by
    have h1 : i ≠ j := fun e => by rw [e] at hi; omega
    have h2 : i ≠ k := fun e => by rw [e] at hi; omega
    have h3 : j ≠ k := fun e => by rw [e] at hj; omega
    simp [S,h1,h2,h3]
  have hr : Recurs 1 S.card := by
    apply B.flat (e:=0) (r:=1) S (fun _ => x)
    intro l
    obtain ⟨a,b,c,hf⟩ := hx l
    refine ⟨1,c,one_ne_zero,fun _ => a,fun z hz => ?_⟩
    rw [Fin.sum_univ_one,hf,fy z hz]
    ring
  have := recurs_le stable_one hr
  rw [L_one] at this
  omega

theorem Family.plane_bound (f : Family 2 n) : n ≤ 4 := by
  by_contra! hn
  letI : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨k,⟨B⟩⟩ := f.integral_base (⟨0,by omega⟩ : Fin n)
  have hk := B.free.dim_le B.mem
  have hp := B.positive
  have hd : 2*L 1 < n := by rw [L_one]; omega
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · obtain ⟨b,hb,i,j,ne,two⟩ := B.segment
    exact hd.not_ge (f.two_levels stable_one hb ne two)
  have many : 4 < (univ.image (fun i l => B.b l i)).card := by
    have h := card_le_mul_card_image (f := fun i l => B.b l i) univ (L 0) fun z _ =>
      recurs_le stable_zero (B.fiber (e:=0) _ z fun i hi => congrFun (mem_filter.mp hi).2)
    rw [card_univ,Fintype.card_fin,L_zero] at h
    omega
  obtain ⟨x,y,fr,ht,hm⟩ := classify B.b B.hollow many (B.wide_of_double stable_one hd)
  obtain ⟨i,ix,iy⟩ := ht.2.1
  obtain ⟨j,jx,jy⟩ := ht.2.2.1
  obtain ⟨k,kx,ky⟩ := ht.2.2.2
  have forms (l : Fin 2) : Form x y (B.b l) := by
    fin_cases l
    · exact fr.xform
    · exact fr.yform
  rcases hm.1 with ⟨t,tx,ty⟩|⟨t,tx,ty⟩
  · exact no_side B forms ix iy tx ty jx jy
  · refine no_side B (x:=y) (y:=x) ?_ iy ix ty tx ky kx
    intro l
    obtain ⟨a,b,c,h⟩ := forms l
    exact ⟨b,a,c,fun z => by rw [h]; ring⟩

theorem L_two : L 2 = 4 := by
  obtain ⟨f⟩ := extremal_family 2
  apply le_antisymm f.plane_bound
  have h := dimension_step 1
  rw [L_one] at h
  exact h

assert_kernel_only Family.plane_bound
assert_kernel_only L_two
end Zakharov
