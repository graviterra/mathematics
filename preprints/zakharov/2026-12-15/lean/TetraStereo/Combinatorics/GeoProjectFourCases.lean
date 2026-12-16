import TetraStereo.Combinatorics.GeoProjectCovers

/-! # Reduction of any deficient four-dimensional twenty-one to the third dilate -/
namespace Zakharov.Family
open Finset Plane
open scoped Classical
variable {n : ℕ}

private theorem side4 (cap : L 3 ≤ 9) {f : Family 4 n} {x : Row (Fin n)}
    (h : f.Global x) {i j : Fin n} (ne : x i ≠ x j) (c : ℤ) :
    #(univ.filter fun k => x k = c) ≤ 9 := by
  apply le_trans _ cap
  exact recurs_le stable_three (f.level_recurs h ne _ c (fun _ hk => (mem_filter.mp hk).2))

theorem plane_cap4 (cap : L 3 ≤ 9) (f : Family 4 n) (b : Fin 2 → Row (Fin n))
    (h : ∀ i, f.Global (b i)) (free : f.Free b) (ho : HollowImage b) : n ≤ 19 := by
  by_contra! hn
  have fiber (S : Finset (Fin n)) (z : Fin 2 → ℤ) (hz : ∀ i ∈ S, ∀ l, b l i = z l) :
      #S ≤ 4 := by
    rw [← L_two]
    exact recurs_le stable_two (free.fiber (e:=2) h S z hz)
  have count : 4 < #(univ.image fun i l => b l i) := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ 4 fun z _ =>
      fiber _ z fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    omega
  obtain ⟨x,y,fr,ht,_⟩ := classify b ho count
    (free.wide h stable_three (by omega))
  have pop_le (p q : ℤ) : pop x y p q ≤ 4 := by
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
  have := ma.trans_le (side4 cap hxy (i:=i) (j:=j) (by omega) 2)
  have := mb.trans_le (side4 cap hx (i:=i) (j:=j) (by omega) 0)
  have := mc.trans_le (side4 cap hy (i:=i) (j:=k) (by omega) 0)
  have := pop_le 1 0
  have := pop_le 1 1
  have := pop_le 0 1
  have := ht.total
  omega


assert_kernel_only plane_cap4
end Zakharov.Family

namespace Zakharov
open Family
theorem four21_cases (h : SolidClassification) (g : Family 4 21) (k : ℕ) (B : Base g k) :
    k = 4 ∨ ∃ Q : Base g 3, Ten.Fits (fun i j => Q.b j i) Ten.model7 := by
  have cap := (three_eq h).le
  have lo := B.positive
  have hi := B.free.dim_le B.mem
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl|rfl|rfl|rfl
  · obtain ⟨r,hr,i,j,ne,he⟩ := B.segment
    have := g.two_levels stable_three hr ne he
    omega
  · have := plane_cap4 cap g B.b B.mem B.free B.hollow
    omega
  · rcases h B.b B.free.full B.hollow (B.four_sites (by decide)) with proj|covered
    · obtain ⟨z,hz,hf,ho⟩ := B.project proj
      have := plane_cap4 cap g z hz hf ho
      omega
    · exact Or.inr ⟨B,FourCover.tetra_only B cap covered⟩
  · exact Or.inl rfl

assert_kernel_only four21_cases
end Zakharov
