import TetraStereo.Combinatorics.GeoPlaneSmallTwo
import TetraStereo.Combinatorics.GeoPlaneSites

/-!
# Every hollow planar projection in dimension three has at most nine labels

The two rows may be any independent global rows. They need not span the
module of bounded rows. In particular a larger configuration cannot admit
even a single hollow projection of this kind.
-/
namespace Zakharov.Family
open Filter Finset Plane
open scoped Classical
variable {n d k e : ℕ}

theorem Free.fiber {f : Family (k+e) n} {b : Fin k → Row (Fin n)}
    (free : f.Free b) (h : ∀ i, f.Global (b i)) (S : Finset (Fin n))
    (z : Fin k → ℤ) (hz : ∀ i ∈ S, ∀ l, b l i = z l) :
    Recurs e S.card := by
  intro M
  have big : ∀ᶠ j in (u : Filter ℕ), M ≤ j :=
    (eventually_ge_atTop M).filter_mono (Ultrafilter.of_le _)
  obtain ⟨j,hM,Y,hy⟩ := (big.and (f.complements b h free)).exists
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  letI : NeZero (f.p j) := ⟨(f.prime j).ne_zero⟩
  let g : Fin S.card ≃ ↥S := S.equivFin.symm
  let i (a : Fin S.card) := (g a).val
  refine ⟨f.p j,hM.trans (f.grows j),f.prime j,fun a l => Y l (i a),?_⟩
  intro a hr s t
  apply g.injective
  apply Subtype.ext
  apply f.hollow j (fun q => i (a q)) _ s t
  have hY (l : Fin e) : ∑ q, Y l (i (a q)) = 0 := by
    simpa [sum_apply] using congrFun hr l
  have fixed (q l) : b l (i (a q)) = z l := hz _ (g _).property l
  funext l
  obtain ⟨p,c,w,hw⟩ := hy (fun i => f.X j i l)
    ⟨0,fun t => if t = l then 1 else 0,fun i => by simp⟩
  simp only [sum_apply,Pi.zero_apply,hw,fixed,sum_add_distrib]
  rw [sum_comm]
  simp [← mul_sum,hY,nsmul_eq_mul]

theorem Free.wide {f : Family (d+1) n} {b : Fin 2 → Row (Fin n)}
    (free : f.Free b) (h : ∀ i, f.Global (b i))
    (st : Stabilizes d) (many : 2 * L d < n) : Wide (b 0) (b 1) := by
  intro a c nz p q hv
  let r := fun i => a*b 0 i + c*b 1 i
  let i : Fin n := ⟨0,by omega⟩
  have hr : f.Global r := linear (h 0) (h 1) a c
  have ne : ∃ j, r i ≠ r j := by
    by_contra! he
    have nonzero : ∀ᶠ j in (u : Filter ℕ),
        (a:ZMod (f.p j)) ≠ 0 ∨ (c:ZMod (f.p j)) ≠ 0 :=
      nz.elim (fun ha => (f.eventually_ne ha).mono (fun _ h => Or.inl h))
              (fun hc => (f.eventually_ne hc).mono (fun _ h => Or.inr h))
    obtain ⟨j,ind,hz⟩ := (free.and nonzero).exists
    have hm := (ind (-(r i : ZMod (f.p j))) ![a,c] (fun k => by
      rw [he k]
      simp only [r,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
        Int.cast_add,Int.cast_mul,neg_add_cancel])).2
    exact hz.elim (fun h => h (hm 0)) (fun h => h (hm 1))
  obtain ⟨j,hj⟩ := ne
  refine many.not_ge (f.two_levels st hr hj ?_)
  intro t
  change ∀ i, r i = p ∨ r i = q at hv
  have := hv i
  have := hv j
  have := hv t
  omega

private theorem side {f : Family 3 n} {x : Row (Fin n)}
    (h : f.Global x) {i j : Fin n} (ne : x i ≠ x j) (c : ℤ) :
    #(univ.filter fun k => x k = c) ≤ 4 := by
  rw [← L_two]
  exact recurs_le stable_two (f.level_recurs h ne _ c (fun _ hk => (mem_filter.mp hk).2))

theorem plane_cap (f : Family 3 n) (b : Fin 2 → Row (Fin n))
    (h : ∀ i, f.Global (b i)) (free : f.Free b) (ho : HollowImage b) : n ≤ 9 := by
  by_contra! hn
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
  omega

assert_kernel_only Free.fiber
assert_kernel_only Free.wide
assert_kernel_only plane_cap
end Zakharov.Family
