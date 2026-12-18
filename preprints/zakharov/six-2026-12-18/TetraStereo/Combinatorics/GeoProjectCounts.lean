import TetraStereo.Combinatorics.GeoProjectChild

/-! # Counting one chosen side in an arbitrary hollow projection -/
namespace Zakharov.Family
open Finset Plane
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {x y : Row (Fin n)}

theorem project_shape (cap : L 3 ≤ 9) (hn : L 5 < n) (b : Fin 2 → Row (Fin n))
    (h : ∀ i, f.Global (b i)) (free : f.Free b) (ho : HollowImage b) :
    ∃ x y, f.Global x ∧ f.Global y ∧ Triangle x y := by
  have many := edel.trans_lt hn
  letI : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have fiber (S : Finset (Fin n)) (z : Fin 2 → ℤ) (hz : ∀ i ∈ S, ∀ l, b l i = z l) :
      #S ≤ 9 := by
    apply le_trans _ cap
    exact recurs_le stable_three (free.fiber (e:=3) h S z hz)
  have count : 4 < #(univ.image fun i l => b l i) := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ 9 fun z _ =>
      fiber _ z fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    omega
  obtain ⟨x,y,fr,ht,_⟩ := classify b ho count
    (free.wide h stable_four ((dimension_step 4).trans_lt hn))
  have glob (z) (hz : Form (b 0) (b 1) z) : f.Global z := by
    obtain ⟨a,c,r,hr⟩ := hz
    rw [show z = (fun i => 1*(a*b 0 i+c*b 1 i) + 1*r) by funext i; simp [hr]]
    exact linear (linear (h 0) (h 1) a c) (f.const_global r) 1 1
  exact ⟨x,y,glob x fr.uform,glob y fr.vform,ht⟩

private theorem small_side {a b c u v w N h : ℕ}
    (hu : u ≤ 9) (hv : v ≤ 9) (hw : w ≤ 9) (ha : b+c+u ≤ h)
    (hb : a+c+v ≤ h) (hc : a+b+w ≤ h)
    (total : a+b+c+u+v+w = N) (hh : 43 ≤ N) (le : 2*h < N) :
    5 ≤ u ∧ (u ≤ 8 → (5 ≤ b ∧ 5 ≤ c) ∧
      (b+c+u ≤ 18 → b = 5 ∧ u = 8 ∧ c = 5 ∧ a+b+w = 21 ∧ a+c+v = 21)) := by
  omega

private theorem side5 {v : Row (Fin n)} (hv : f.Global v)
    {i j : Fin n} (ne : v i ≠ v j) (c : ℤ) :
    #(univ.filter fun k => v k = c) ≤ L 4 :=
  recurs_le stable_four (f.level_recurs hv ne _ c (fun _ hk => (mem_filter.mp hk).2))

theorem project_counts (cap : L 3 ≤ 9) (hn : L 5 < n)
    (hx : f.Global x) (hy : f.Global y) (ht : Triangle x y) :
    let I := fun i => y i = 0
    5 ≤ level I x 1 ∧ (level I x 1 ≤ 8 → (5 ≤ level I x 0 ∧ 5 ≤ level I x 2) ∧
      (mass I ≤ 18 → level I x 0 = 5 ∧ level I x 1 = 8 ∧ level I x 2 = 5 ∧
        mass (fun i => x i = 0) = 21 ∧ mass (fun i => x i+y i=2) = 21)) := by
  obtain ⟨i,ix,iy⟩ := ht.2.1
  obtain ⟨j,jx,jy⟩ := ht.2.2.1
  obtain ⟨k,kx,ky⟩ := ht.2.2.2
  have hxy : f.Global (fun i => x i+y i) := by simpa [Global] using linear hx hy 1 1
  have free : f.Free ![x,y] := f.plane_free (t:=j) (a:=i) (i:=k) (by omega)
    (by norm_num [area,ix,iy,jx,jy,kx,ky])
  have mem (l) : f.Global (![x,y] l) := by fin_cases l; exact hx; exact hy
  have pop_le (p q : ℤ) : pop x y p q ≤ 9 := by
    apply le_trans _ cap
    apply recurs_le stable_three
    refine free.fiber (e:=3) mem _ ![p,q] ?_
    intro t ht l
    fin_cases l
    · exact (mem_filter.mp ht).2.1
    · exact (mem_filter.mp ht).2.2
  have ma : pop x y 0 2 + pop x y 2 0 + pop x y 1 1 =
      (univ.filter fun i => x i+y i=2).card :=
    side_total (fun i => by have := ht.1 i; omega) (by decide)
  have mb : pop x y 0 0 + pop x y 0 2 + pop x y 0 1 =
      (univ.filter fun i => x i=0).card :=
    side_total (fun i => by have := ht.1 i; omega) (by decide)
  have mc : pop x y 0 0 + pop x y 2 0 + pop x y 1 0 =
      (univ.filter fun i => y i=0).card :=
    side_total (fun i => by have := ht.1 i; omega) (by decide)
  have A := ma.trans_le (side5 hxy (i:=i) (j:=j) (by omega) 2)
  have D := mb.trans_le (side5 hx (i:=i) (j:=j) (by omega) 0)
  have P := mc.trans_le (side5 hy (i:=i) (j:=k) (by omega) 0)
  have q := small_side (a:=pop x y 0 2) (b:=pop x y 0 0) (c:=pop x y 2 0)
    (pop_le 1 0) (pop_le 1 1) (pop_le 0 1) P A (by omega)
    (by have := ht.total; omega) (show 43 ≤ n from edel.trans_lt hn) ((dimension_step 4).trans_lt hn)
  dsimp only
  unfold level
  simp only [mass_filter]
  rw [← ma,← mb,← mc]
  simpa only [pop,and_comm,add_comm,add_left_comm,add_assoc] using q

assert_kernel_only project_shape
assert_kernel_only project_counts
end Zakharov.Family
