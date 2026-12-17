import TetraStereo.Combinatorics.WidePin

/-!
# Standard coordinates for the exceptional triangle

Move the uniquely underfull midpoint to (1,0) by an integral affine
involution. The resulting coordinate rows still form a basis of the entire
global bounded row module modulo constants. Apply the side obstruction
again in these coordinates to identify the obstructing support itself.
-/
namespace Zakharov.Family
open Finset Plane
open scoped Classical
variable {n d : ℕ} {f : Family d n} {x y : Row (Fin n)}

theorem Base.rebase_triangle (B : Base f 2)
    (fr : Frame (B.b 0) (B.b 1) x y) (h : Triangle x y) :
    ∃ D : Base f 2, D.b 0 = x ∧ D.b 1 = y := by
  have glob (u) (hu : Form (B.b 0) (B.b 1) u) : f.Global u := by
    obtain ⟨a,c,v,hv⟩ := hu
    rw [show u = (fun i => v + ∑ l, ![a,c] l * B.b l i) by
      funext i; simp [Fin.sum_univ_two,hv]; ring]
    exact B.affine _ _
  refine ⟨⟨![x,y],?_,f.free_of_integral _ ?_,?_⟩,rfl,rfl⟩
  · intro l
    fin_cases l
    · exact glob x fr.uform
    · exact glob y fr.vform
  · intro c a ha
    obtain ⟨i,ix,iy⟩ := h.2.1
    obtain ⟨j,jx,jy⟩ := h.2.2.1
    obtain ⟨k,kx,ky⟩ := h.2.2.2
    have hi := ha i
    have hj := ha j
    have hk := ha k
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      ix,iy,jx,jy,kx,ky] at hi hj hk
    have hc : c = 0 := by omega
    have h0 : a 0 = 0 := by omega
    have h1 : a 1 = 0 := by omega
    refine ⟨hc,?_⟩
    intro l
    fin_cases l
    · exact h0
    · exact h1
  · intro r hr
    have form : Form (B.b 0) (B.b 1) r := by
      obtain ⟨c,a,ha⟩ := B.span r hr
      refine ⟨a 0,a 1,c,fun i => ?_⟩
      rw [ha,Fin.sum_univ_two]
      ring
    obtain ⟨u,v,w,hw⟩ := form.comp fr.xform fr.yform
    refine ⟨w,![u,v],fun i => ?_⟩
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hw]
    ring

private theorem standard (h : Triangle x y) (e : ExceptionalTriangle x y) :
    ∃ u v : Row (Fin n), Frame x y u v ∧ Triangle u v ∧ pop u v 1 0 = 8 := by
  have fx : Form x y x := ⟨1,0,0,fun _ => by ring⟩
  have fy : Form x y y := ⟨0,1,0,fun _ => by ring⟩
  rcases e with e|e|e
  · let z := fun i => 2-x i-y i
    have fr : Frame x y x z :=
      ⟨fx,⟨-1,-1,2,fun i => by unfold z; ring⟩,⟨1,0,0,fun _ => by ring⟩,
        ⟨-1,-1,2,fun i => by unfold z; ring⟩⟩
    obtain ⟨i,ix,iy⟩ := h.2.1
    obtain ⟨j,jx,jy⟩ := h.2.2.1
    obtain ⟨k,kx,ky⟩ := h.2.2.2
    refine ⟨x,z,fr,⟨?_,⟨k,kx,by simp [z,kx,ky]⟩,⟨j,jx,by simp [z,jx,jy]⟩,
      ⟨i,ix,by simp [z,ix,iy]⟩⟩,?_⟩
    · intro t
      have := h.1 t
      unfold z
      omega
    · have eq : pop x z 1 0 = pop x y 1 1 := by
        apply congrArg Finset.card
        apply filter_congr
        intro t _
        unfold z
        omega
      exact eq.trans e.2.2.2.1
  · exact ⟨x,y,⟨fx,fy,fx,fy⟩,h,e.2.2.2.1⟩
  · have fr : Frame x y y x :=
      ⟨fy,fx,⟨0,1,0,fun _ => by ring⟩,⟨1,0,0,fun _ => by ring⟩⟩
    obtain ⟨i,ix,iy⟩ := h.2.1
    obtain ⟨j,jx,jy⟩ := h.2.2.1
    obtain ⟨k,kx,ky⟩ := h.2.2.2
    refine ⟨y,x,fr,⟨?_,⟨i,iy,ix⟩,⟨k,ky,kx⟩,⟨j,jy,jx⟩⟩,?_⟩
    · intro t
      have := h.1 t
      omega
    · have eq : pop y x 1 0 = pop x y 0 1 := by simp only [pop,and_comm]
      exact eq.trans e.2.2.2.1

variable {g : Family 5 n}

theorem Base.orient (B : Base g 2) (hn : L 5 < n) (cap : L 3 ≤ 9) :
    ∃ D : Base g 2,
      let x := D.b 0
      let y := D.b 1
      Triangle x y ∧ Thin D (fun i => y i = 0) x ∧
        Pattern (pop x y 0 2) (pop x y 0 0) (pop x y 2 0)
          (pop x y 1 0) (pop x y 1 1) (pop x y 0 1) := by
  obtain ⟨x,y,fr,ht,hm⟩ := B.triangle stable_three stable_four hn
  obtain ⟨_,_,_,_,hp⟩ := B.pin hn cap fr ht hm
  obtain ⟨u,v,frame,h,h8⟩ := standard ht hp
  obtain ⟨D,hu,hv⟩ := B.rebase_triangle (fr.trans frame) h
  have fd : Frame (D.b 0) (D.b 1) u v := by
    rw [hu,hv]
    have fu : Form u v u := ⟨1,0,0,fun _ => by ring⟩
    have fv : Form u v v := ⟨0,1,0,fun _ => by ring⟩
    exact ⟨fu,fv,fu,fv⟩
  have mid := h.midpoints (Plane.size fd (D.site_bound stable_three hn))
  obtain ⟨_,_,_,_,ep⟩ := D.pin hn cap fd h mid
  have pa : Pattern (pop u v 0 2) (pop u v 0 0) (pop u v 2 0)
      (pop u v 1 0) (pop u v 1 1) (pop u v 0 1) := by
    simp only [ExceptionalTriangle,Pattern] at ep
    unfold Pattern
    omega
  refine ⟨D,?_⟩
  dsimp only
  rw [hu,hv]
  refine ⟨h,?_,pa⟩
  rcases D.thin_at hn fd h mid with s|s|s
  · exact s
  · have small := s.middle
    unfold level at small
    rw [mass_filter] at small
    have ht' : pop u v 0 1 ≤ 8 := small
    exact False.elim (by have := pa.2.2.2.2.2; omega)
  · have small := s.middle
    unfold level at small
    rw [mass_filter] at small
    have ht' : pop u v 1 1 ≤ 8 := by
      apply le_trans _ small
      apply card_le_card
      intro i hi
      obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact False.elim (by have := pa.2.2.2.2.1; omega)

assert_kernel_only Base.rebase_triangle
assert_kernel_only Base.orient
end Zakharov.Family
