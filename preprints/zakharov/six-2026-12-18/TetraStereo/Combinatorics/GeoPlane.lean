import TetraStereo.Combinatorics.GeoPlaneAxes

/-!
# Planar hollow images without two-level directions

More than four distinct sites force an affine unimodular copy of the
twice-dilated standard triangle. At least two of its three midpoints
are occupied.
-/
namespace Zakharov.Family.Plane
open Finset
open scoped Classical
variable {n : ℕ} {x y u v : Fin n → ℤ} {i j : Fin n}

theorem align (h : Hollow x y) (hdep : Deep y)
    (hi : x i = 0) (hiy : y i = 0) (hj : 2 ≤ x j) (hjy : y j = 0) :
    ∃ u v, Frame x y u v ∧ Triangle u v := by
  by_cases hex : ∃ k, 2 ≤ y k
  · obtain ⟨k,hk⟩ := hex
    obtain ⟨u,fr,ht⟩ := shear h hi hiy hj hjy hk
    exact ⟨u,y,fr,ht⟩
  push_neg at hex
  have ht := hdep 0 1
  push_neg at ht
  obtain ⟨t,ht,ht'⟩ := ht
  have hneg : y t < 0 := by have := hex t; omega
  have le (r) : y r ≤ 0 := by
    by_contra! hpos
    exact hneg.not_ge (one_side h hi hiy hj hjy hpos t)
  have hk := hdep 0 (-1)
  push_neg at hk
  obtain ⟨k,hk,hk'⟩ := hk
  let v := fun a => -y a
  have fr : Frame x y x v :=
    ⟨⟨1,0,0,by intro a; ring⟩,⟨0,-1,0,by intro a; unfold v; ring⟩,
     ⟨1,0,0,by intro a; ring⟩,⟨0,-1,0,by intro a; unfold v; ring⟩⟩
  have hk'' : 2 ≤ v k := by unfold v; have := le k; omega
  obtain ⟨u,fr',hu⟩ := shear (h.change fr.xform fr.yform) hi (by simp [v,hiy]) hj
    (by simp [v,hjy]) hk''
  exact ⟨u,v,fr.trans fr',hu⟩

theorem size {b : Fin 2 → Row (Fin n)} (fr : Frame (b 0) (b 1) x y)
    (count : 4 < (univ.image (fun i l => b l i)).card) :
    4 < (univ.image (fun i => (x i,y i))).card := by
  obtain ⟨a,c,d,h⟩ := fr.xform
  obtain ⟨e,f,g,k⟩ := fr.yform
  let P : ℤ × ℤ → Fin 2 → ℤ :=
    fun z => ![a*z.1+c*z.2+d,e*z.1+f*z.2+g]
  have he : (fun i l => b l i) = fun i => P (x i,y i) := by
    funext i l
    fin_cases l
    · exact h i
    · exact k i
  rw [he] at count
  have hle := card_image_le (s:=univ.image (fun i => (x i,y i))) (f:=P)
  rw [image_image] at hle
  exact count.trans_le hle

def Midpoints (x y : Fin n → ℤ) :=
  let a := ∃ i, x i = 1 ∧ y i = 0
  let b := ∃ i, x i = 0 ∧ y i = 1
  let c := ∃ i, x i = 1 ∧ y i = 1
  (a ∨ b) ∧ (a ∨ c) ∧ (b ∨ c)

theorem Triangle.midpoints (h : Triangle x y)
    (count : 4 < (univ.image (fun i => (x i,y i))).card) : Midpoints x y := by
  have more (p : ℤ × ℤ) : ∃ i, (x i,y i) ∉ ({(0,0),(2,0),(0,2),p} : Finset (ℤ × ℤ)) := by
    by_contra! hn
    let S : Finset (ℤ × ℤ) := {(0,0),(2,0),(0,2),p}
    have le : S.card ≤ 4 := by
      unfold S
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    exact count.not_ge ((card_le_card (image_subset_iff.mpr fun i _ => hn i)).trans le)
  unfold Midpoints
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := more (1,1)
    simp at hi
    have ht := h.1 i
    by_contra! hn
    have := hn.1 i
    have := hn.2 i
    omega
  · obtain ⟨i,hi⟩ := more (0,1)
    simp at hi
    have ht := h.1 i
    by_contra! hn
    have := hn.1 i
    have := hn.2 i
    omega
  · obtain ⟨i,hi⟩ := more (1,0)
    simp at hi
    have ht := h.1 i
    by_contra! hn
    have := hn.1 i
    have := hn.2 i
    omega

theorem classify (b : Fin 2 → Row (Fin n)) (h : HollowImage b)
    (count : 4 < (univ.image (fun i l => b l i)).card) (wide : Wide (b 0) (b 1)) :
    ∃ x y, Frame (b 0) (b 1) x y ∧ Triangle x y ∧ Midpoints x y := by
  have ho : Hollow (b 0) (b 1) := by
    intro θ hp ht r s hr hs
    refine h θ hp ht ![r,s] ?_
    intro l
    fin_cases l
    · exact hr
    · exact hs
  obtain ⟨i,j,hne,hx,hy⟩ := pair b count
  obtain ⟨u,v,fr,hi,hiy,hj,hjy,dep⟩ := axes wide hne hx hy
  obtain ⟨x,y,fr',ht⟩ := align (ho.change fr.xform fr.yform) dep hi hiy hj hjy
  exact ⟨x,y,fr.trans fr',ht,ht.midpoints (size (fr.trans fr') count)⟩

assert_kernel_only Triangle.midpoints
assert_kernel_only classify
end Zakharov.Family.Plane
