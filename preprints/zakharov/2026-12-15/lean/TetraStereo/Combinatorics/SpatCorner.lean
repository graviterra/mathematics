import TetraStereo.Combinatorics.SpatSimplex

/-! Normalize the three corner heights and bound every other lift. -/
namespace Zakharov.Slice.Spatial.Simplex
open Family
variable {m : ℕ} {b : Fin 3 → Row (Fin m)} {i j l : Fin m}

private theorem pool_mem {a f d x y z : ℤ} (good : range a f d)
    (X : 0 ≤ x) (Y : 0 ≤ y) (H : x+y ≤ 3)
    (here : allowed a f d x y z) : (x,y,z) ∈ pool a f d := by
  let u := 3-x-y
  let h := max u (max x y)
  have ha : 0 ≤ h-u ∧ h-u ≤ 3 := by unfold h u; omega
  have hf : 0 ≤ h-x ∧ h-x ≤ 3 := by unfold h u; omega
  have hd : 0 ≤ h-y ∧ h-y ≤ 3 := by unfold h u; omega
  have hh : h ≤ 3 := by unfold h u; omega
  have prod (r s : ℤ) (hr : 0 ≤ r ∧ r ≤ 3) (hs : -1 ≤ s ∧ s ≤ 2) :
      -3 ≤ r*s ∧ r*s ≤ 6 :=
    ⟨by nlinarith only [hr.1,hr.2,hs.1],by nlinarith only [hr.1,hr.2,hs.2]⟩
  unfold range at good
  have pa := prod _ a ha (by omega)
  have pf := prod _ f hf (by omega)
  have pd := prod _ d hd (by omega)
  have val : 0 ≤ (h-u)*a+(h-x)*f+(h-y)*d+3*z ∧
      (h-u)*a+(h-x)*f+(h-y)*d+3*z ≤ 3*h := by
    simp only [allowed,decide_eq_true_eq] at here
    exact here.2
  have lo : -6 ≤ z := by omega
  have hi : z ≤ 6 := by omega
  refine List.mem_filter.mpr ⟨?_,here⟩
  apply List.mem_flatMap.mpr
  refine ⟨x.toNat,List.mem_range.mpr (show x.toNat < 4 by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨y.toNat,List.mem_range.mpr (show y.toNat < 4 by omega),List.mem_map.mpr ?_⟩
  refine ⟨(z+6).toNat,List.mem_range.mpr (show (z+6).toNat < 14 by omega),?_⟩
  exact Prod.ext (show (x.toNat:ℤ) = x by omega)
    (Prod.ext (show (y.toNat:ℤ) = y by omega) (show ((z+6).toNat:ℤ)-6=z by omega))

theorem solve (hf : Full b) (ho : HollowImage b) (frame : Frame b i j l)
    (band : Band b 1 1 0) (good : range (b 2 i) (b 2 j) (b 2 l))
    (done : Cased (b 2 i) (b 2 j) (b 2 l)) : solved b := by
  obtain ⟨t,ok⟩ := done
  obtain ⟨xi,yi,xj,yj,xl,yl,small⟩ := frame
  refine t.sound _ hf ho ?_ _ _ ?_ ?_ ok
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact band
  · intro r
    obtain ⟨x,y,s⟩ := small r
    let u := 3-b 0 r-b 1 r
    let h := max u (max (b 0 r) (b 1 r))
    have q := band i j l r (h-u) (h-b 0 r) (h-b 1 r) 3
      (by unfold h; omega) (by unfold h; omega) (by unfold h; omega) (by decide)
      (by rw [xi,xj,xl]; unfold u;ring)
      (by rw [yi,yj,yl]; unfold u;ring)
    rw [mul_zero,zero_add,mul_one,show h-u + (h-b 0 r) + (h-b 1 r) + 3 = 3*h by
      unfold u; ring] at q
    exact pool_mem good x y s (decide_eq_true ⟨s,q⟩)
  · intro p hp
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨i,by simp [pt,xi,yi]⟩
    · exact ⟨j,by simp [pt,xj,yj]⟩
    · exact ⟨l,by simp [pt,xl,yl]⟩

theorem normalize (ho : HollowImage b) (frame : Frame b i j l) :
    ∃ M : Move, M.ok ∧ Frame (M.rows b) i j l ∧ Band (M.rows b) 1 1 0 ∧
      range (M.rows b 2 i) (M.rows b 2 j) (M.rows b 2 l) := by
  obtain ⟨xi,yi,xj,yj,xl,yl,small⟩ := frame
  have center : Interior b 1 1 := by
    apply interior_of_mixes (Nat.zero_lt_of_lt i.isLt)
    intro r
    have := small r
    exact ⟨i,j,l,b 0 r+b 1 r,3-b 0 r,3-b 1 r,3,by omega,by omega,by omega,by decide,
      by omega,by rw [xi,xj,xl];ring,by rw [yi,yj,yl];ring⟩
  obtain ⟨k,hk⟩ := exists_band ho center
  have avg := hk i j l i 1 1 1 0 (by decide) (by decide) (by decide) le_rfl
    (by rw [xi,xj,xl];ring) (by rw [yi,yj,yl];ring)
  let X := (b 2 j-b 2 i)/3
  let Y := (b 2 l-b 2 i)/3
  let t := X+Y-k
  refine ⟨adjust X Y t,adjust_ok _ _ _,?_,?_,?_⟩
  · simpa [Frame,adjust,Move.rows,Move.apply,Fin.sum_univ_succ] using
      (show Frame b i j l from ⟨xi,yi,xj,yj,xl,yl,small⟩)
  · have H := adjust_band hk X Y t
    rwa [show k+t-X*1-Y*1 = 0 by unfold t;ring] at H
  · simp [range,adjust,Move.rows,Move.apply,Fin.sum_univ_succ,xi,yi,xj,yj,xl,yl]
    unfold t X Y
    omega

assert_kernel_only solve
assert_kernel_only normalize
end Zakharov.Slice.Spatial.Simplex
