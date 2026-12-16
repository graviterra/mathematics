import TetraStereo.Combinatorics.GeoProjectLarge
import TetraStereo.Combinatorics.GeoNineRows

/-!
# An exact triangle obstruction for a four-dimensional family

All three side caps together permit nineteen labels only when the
corner weights are a permutation of 2, 2, 3 or 2, 3, 3. An edge
with nine labels then violates the sum congruence on a coordinate row.
-/
namespace Zakharov.Family
open Finset Plane
open scoped Classical
variable {n : ℕ}

theorem level_nine_sum (h : SolidClassification) {f : Family 4 n}
    {x y : Row (Fin n)} (hx : f.Global x) (hy : f.Global y)
    {i j : Fin n} (ne : x i ≠ x j) (c : ℤ)
    (size : #(univ.filter fun t => x t = c) = 9) :
    (3:ℤ) ∣ ∑ t ∈ univ.filter (fun t => x t = c), y t := by
  let S := univ.filter fun t => x t = c
  let e : Fin 9 ≃ ↥S := (finCongr size.symm).trans S.equivFin.symm
  let g : Fin 9 ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have free : f.Free (fun _ : Fin 1 => x) := by
    apply f.free_of_integral
    intro r p h
    simp only [Fin.sum_univ_one] at h
    have p0 : p 0 = 0 := (mul_eq_zero.mp (show p 0 * (x i - x j) = 0 from by
      linear_combination h i - h j)).resolve_right (sub_ne_zero.mpr ne)
    exact ⟨by simpa [p0] using h i,fun t => by fin_cases t;exact p0⟩
  obtain ⟨G,hG⟩ := f.compress g hx free c (fun i => (mem_filter.mp (e i).property).2)
  have hy' : G.Global (fun i => y (e i).val) := by
    unfold Global
    rw [hG]
    apply ((f.subfamily g).affine _ _).mpr
    refine ((f.affine _ _).mp hy).mono ?_
    rintro _ ⟨a,b,hb⟩
    exact ⟨a,b,fun i _ => hb (g i) trivial⟩
  have eq : ∑ i : Fin 9, y (e i).val = ∑ i ∈ S, y i := by
    calc
      _ = ∑ i : ↥S, y i.val := Fintype.sum_equiv e _ _ (fun i => rfl)
      _ = _ := Finset.sum_attach S y
  rw [← eq]
  exact nine_sum h G _ hy'

private theorem side_moment {x y z : Row (Fin n)} {I : Fin n → Prop} [DecidablePred I]
    {a b c d : ℤ}
    (v : ∀ i, (if I i then z i else 0) =
        (if x i = a ∧ y i = b then (2:ℤ) else 0) +
        (if x i = c ∧ y i = d then (1:ℤ) else 0)) :
    ∑ i ∈ univ.filter I, z i = 2*(pop x y a b : ℤ) + pop x y c d := by
  rw [sum_filter]
  simpa only [pop,sum_add_distrib,← sum_filter,sum_const,
    nsmul_eq_mul,one_mul,mul_comm] using
    sum_congr (s₁:=univ) rfl (fun i _ => v i)

private theorem side4 (cap : L 3 ≤ 9) {f : Family 4 n} {x : Row (Fin n)}
    (h : f.Global x) {i j : Fin n} (ne : x i ≠ x j) (c : ℤ) :
    #(univ.filter fun k => x k = c) ≤ 9 := by
  apply le_trans _ cap
  exact recurs_le stable_three (f.level_recurs h ne _ c (fun _ hk => (mem_filter.mp hk).2))

theorem plane18 (models : SolidClassification) (f : Family 4 n) (b : Fin 2 → Row (Fin n))
    (h : ∀ i, f.Global (b i)) (free : f.Free b) (ho : HollowImage b) : n ≤ 18 := by
  have cap := (three_eq models).le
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
  have la := ma.trans_le (side4 cap hxy (i:=i) (j:=j) (by omega) 2)
  have lb := mb.trans_le (side4 cap hx (i:=i) (j:=j) (by omega) 0)
  have lc := mc.trans_le (side4 cap hy (i:=i) (j:=k) (by omega) 0)
  have pa := pop_le 1 0
  have pb := pop_le 1 1
  have pc := pop_le 0 1
  have tot := ht.total
  have wa : pop x y 0 0 + pop x y 0 2 + pop x y 0 1 = 9 → pop x y 0 1 = 3 := by
    intro nine
    have div := level_nine_sum models hx hy (i:=i) (j:=j) (by omega) 0 (mb.symm.trans nine)
    have eq : ∑ t ∈ univ.filter (fun t => x t = 0), y t =
        2*(pop x y 0 2 : ℤ) + pop x y 0 1 := by
      apply side_moment
      intro t
      have := ht.1 t
      split_ifs <;> omega
    rw [eq] at div
    omega
  have wb : pop x y 0 0 + pop x y 2 0 + pop x y 1 0 = 9 → pop x y 1 0 = 3 := by
    intro nine
    have div := level_nine_sum models hy hx (i:=i) (j:=k) (by omega) 0 (mc.symm.trans nine)
    have eq : ∑ t ∈ univ.filter (fun t => y t = 0), x t =
        2*(pop x y 2 0 : ℤ) + pop x y 1 0 := by
      apply side_moment
      intro t
      have := ht.1 t
      split_ifs <;> omega
    rw [eq] at div
    omega
  omega

assert_kernel_only plane18
end Zakharov.Family
