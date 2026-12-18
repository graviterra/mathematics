import TetraStereo.Combinatorics.GeoThreeCap

/-! # Equality in the planar nine-label bound -/
namespace Zakharov.Family.NinePlane
open Finset Plane
open scoped Classical
variable {n : ℕ}

private theorem side {f : Family 3 n} {x : Row (Fin n)}
    (h : f.Global x) {i j : Fin n} (ne : x i ≠ x j) (c : ℤ) :
    #(univ.filter fun k => x k = c) ≤ 4 := by
  rw [← L_two]
  exact recurs_le stable_two (f.level_recurs h ne _ c (fun _ hk => (mem_filter.mp hk).2))

structure Counts (x y : Row (Fin n)) : Prop where
  A : pop x y 0 0 = 1
  B : pop x y 2 0 = 1
  C : pop x y 0 2 = 1
  AB : pop x y 1 0 = 2
  AC : pop x y 0 1 = 2
  BC : pop x y 1 1 = 2

theorem counts (f : Family 3 n) (b : Fin 2 → Row (Fin n))
    (h : ∀ i, f.Global (b i)) (free : f.Free b) (ho : HollowImage b) (hn : n = 9) :
    ∃ x y, Frame (b 0) (b 1) x y ∧ Triangle x y ∧ Counts x y := by
  have fiber (S : Finset (Fin n)) (z : Fin 2 → ℤ) (hz : ∀ i ∈ S, ∀ l, b l i = z l) :
      #S ≤ 2 := by
    rw [← L_one]
    exact recurs_le stable_one (free.fiber (e:=1) h S z hz)
  have count : 4 < #(univ.image fun i l => b l i) := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ 2 fun z _ =>
      fiber _ z fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    omega
  obtain ⟨x,y,fr,ht,_⟩ := classify b ho count
    (free.wide h stable_two (by rw [L_two]; omega))
  have pop_le (p q : ℤ) : pop x y p q ≤ 2 := by
    obtain ⟨a,c,r,hr⟩ := fr.xform
    obtain ⟨u,v,s,hs⟩ := fr.yform
    apply fiber _ ![a*p+c*q+r,u*p+v*q+s]
    intro i hi l
    obtain ⟨hx,hy⟩ := (mem_filter.mp hi).2
    fin_cases l
    · change b 0 i = a*p+c*q+r
      rw [hr,hx,hy]
    · change b 1 i = u*p+v*q+s
      rw [hs,hx,hy]
  have glob (z) (hz : Form (b 0) (b 1) z) : f.Global z := by
    obtain ⟨a,c,r,hr⟩ := hz
    rw [show z = (fun i => 1*(a*b 0 i+c*b 1 i) + 1*r) by funext i; simp [hr]]
    exact linear (linear (h 0) (h 1) a c) (f.const_global r) 1 1
  obtain ⟨i,ix,iy⟩ := ht.2.1
  obtain ⟨j,jx,jy⟩ := ht.2.2.1
  obtain ⟨k,kx,ky⟩ := ht.2.2.2
  have hx := glob x fr.uform
  have hy := glob y fr.vform
  have hxy : f.Global (fun i => x i+y i) := by simpa [Global] using linear hx hy 1 1
  have ma : pop x y 0 2 + pop x y 2 0 + pop x y 1 1 =
      (univ.filter fun i => x i+y i=2).card :=
    side_total (fun i => by have := ht.1 i; omega) (by decide)
  have mb : pop x y 0 0 + pop x y 0 2 + pop x y 0 1 =
      (univ.filter fun i => x i=0).card :=
    side_total (fun i => by have := ht.1 i; omega) (by decide)
  have mc : pop x y 0 0 + pop x y 2 0 + pop x y 1 0 =
      (univ.filter fun i => y i=0).card :=
    side_total (fun i => by have := ht.1 i; omega) (by decide)
  have := ma.trans_le (side hxy (i:=i) (j:=j) (by omega) 2)
  have := mb.trans_le (side hx (i:=i) (j:=j) (by omega) 0)
  have := mc.trans_le (side hy (i:=i) (j:=k) (by omega) 0)
  have := pop_le 1 0
  have := pop_le 1 1
  have := pop_le 0 1
  have := ht.total
  refine ⟨x,y,fr,ht,?_⟩
  constructor <;> omega

assert_kernel_only counts
end Zakharov.Family.NinePlane
