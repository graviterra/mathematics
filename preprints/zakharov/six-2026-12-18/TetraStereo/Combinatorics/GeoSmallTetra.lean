import TetraStereo.Combinatorics.GeoSmallIncidence
import TetraStereo.Combinatorics.GeoLineNine

/-!
# A rank-three base of a four-dimensional twenty-one cannot fit model 8

In a facet of mass nine, compression retains two actual barycentric
coordinates. Their sums are multiples of three. Only the nine-label
inputs to the argument need the three-dimensional covering hypothesis.
-/
namespace Zakharov
open Finset Family Face
namespace Small
variable {g : Family 4 21} {B : Base g 3} {Y : Array21} {a b c d : I}

def Pulls (B : Base g 3) (Y : Array21) :=
  ∀ l, Generated Y (fun _ => True) (B.b l)

theorem order_sum (hd : Distinct a b c d) (r : I → ℤ) :
    ∑ i, r i = r a + r b + r c + r d := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
  have e : ({a,b,c,d} : Finset I) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [h1,h2,h3,h4,h5,h6,I]
  rw [← e]
  simp [h1,h2,h3,h4,h5,h6,add_assoc]

theorem bary_sum (mem : InChart Y) (hd : Distinct a b c d) (i : Fin 21) :
    Y i a + Y i b + Y i c + Y i d = 3 := by
  rw [← order_sum hd]
  obtain ⟨p,_,he⟩ := mem i
  rw [he,Fin.sum_univ_succ]
  simp [bary]

theorem center_cap (hp : Pulls B Y) (d : I) : (weights Y).o d ≤ 2 := by
  have bound : #(univ.filter fun i => Y i = ctr d) ≤ 2 := by
    rw [← L_one]
    apply recurs_le stable_one
    refine B.flat (r:=0) _ (fun l => Fin.elim0 l) ?_
    intro l
    obtain ⟨u,v,hu,R,hR⟩ := hp l
    refine ⟨u,v + ∑ t, R t * ctr d t,hu,0,fun i hi => ?_⟩
    rw [hR i trivial,(mem_filter.mp hi).2]
    simp
  simpa [weights,entry,sum_boole] using bound

theorem segment_cap (hp : Pulls B Y) (mem : InChart Y) (hd : Distinct a b c d) :
    #(segment Y a d) ≤ 4 := by
  rw [← L_two]
  apply recurs_le stable_two
  apply B.flat (r:=1) _ (fun _ i => Y i b)
  intro l
  obtain ⟨u,v,hu,R,hR⟩ := hp l
  refine ⟨u,v+R a+2*R c,hu,fun _ => R b-R c,fun i hi => ?_⟩
  obtain ⟨h0,h1⟩ := (mem_filter.mp hi).2
  have hc : Y i c = 2 - Y i b := by have := bary_sum mem hd i; omega
  rw [hR i trivial,order_sum hd,Fin.sum_univ_one,h0,h1,hc]
  ring

theorem face_cap (h : SolidClassification) (hp : Pulls B Y) (mem : InChart Y)
    (hd : Distinct a b c d) :
    #(side Y d) ≤ 9 ∧ (#(side Y d) = 9 → (3:ℤ) ∣ ∑ i ∈ side Y d, Y i a) := by
  let v : Fin 2 → Row (Fin 21) := ![fun i => Y i a,fun i => Y i b]
  have gen (l) : Generated (fun i j => v j i) (fun i => i ∈ side Y d) (B.b l) := by
    obtain ⟨u,r,hu,R,hR⟩ := hp l
    refine ⟨u,r+3*R c,hu,![R a-R c,R b-R c],fun i hi => ?_⟩
    have h0 := (mem_filter.mp hi).2
    have hc : Y i c = 3 - Y i a - Y i b := by have := bary_sum mem hd i; omega
    rw [hR i trivial,order_sum hd,h0,hc,Fin.sum_univ_two]
    simp only [v,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  refine ⟨(recurs_le stable_three (B.flat _ v gen)).trans (three_eq h).le,?_⟩
  intro size
  let S := side Y d
  let e : Fin 9 ≃ ↥S := (finCongr size.symm).trans S.equivFin.symm
  obtain ⟨G,hG⟩ := B.compress_parameters (e:=1) S e v gen
  have he : ∑ i : Fin 9, Y (e i).val a = ∑ i ∈ S, Y i a := by
    calc
      _ = ∑ i : ↥S, Y i.val a := Fintype.sum_equiv e _ _ (fun i => rfl)
      _ = _ := sum_attach S (fun i => Y i a)
  rw [← he]
  exact nine_sum h G _ (hG 0)

theorem check (h : SolidClassification) (hp : Pulls B Y) (mem : InChart Y)
    (hd : Distinct a b c d) :
    let W := weights Y
    (W.F a b c d).mass ≤ 9 ∧ W.x b a + W.x c a + W.o d ≤ 4 ∧
      (#(side Y d) = 9 → Coord (W.x a b) (W.x b a) (W.x a c) (W.x c a) (W.o d)) := by
  obtain ⟨m,t,s,_⟩ := count mem hd
  obtain ⟨le,h9⟩ := face_cap h hp mem hd
  refine ⟨m.trans_le le,t.trans_le (segment_cap hp mem hd),fun mass => ?_⟩
  have div := h9 mass
  rw [← s] at div
  unfold moment at div
  unfold Coord
  omega

theorem contradiction21 (h : SolidClassification) (hp : Pulls B Y) (mem : InChart Y) : False := by
  apply Weights.impossible (W:=weights Y)
  refine ⟨center_cap hp,?_,fun _ _ _ _ hd => (count mem hd).2.2.2⟩
  intro a b c d hd
  have h2 : Distinct b a c d := by unfold Distinct at *; grind
  have h3 : Distinct c a b d := by unfold Distinct at *; grind
  obtain ⟨cap,l1,ha⟩ := check h hp mem hd
  obtain ⟨_,l2,hb⟩ := check h hp mem h2
  have l3 := (check h hp mem h3).2.1
  refine ⟨cap,l1,l2,l3,fun eq => ?_⟩
  have e := (count mem hd).1.symm.trans eq
  exact ⟨ha e,hb e⟩

assert_kernel_only contradiction21
end Small

theorem small_tetra (h : SolidClassification) {g : Family 4 21} (B : Base g 3)
    (fit : Ten.Fits (fun i j => B.b j i) Ten.model7) : False := by
  obtain ⟨Y,mem,hp⟩ := fit
  refine Small.contradiction21 (B:=B) (Y:=fun i => Small.bary (Y i)) h ?_
    (fun i => ⟨Y i,mem i,rfl⟩)
  intro l
  obtain ⟨m,c,hm,a,ha⟩ := hp l
  refine ⟨m,c,hm,Fin.cons 0 a,fun i hi => ?_⟩
  rw [ha i hi]
  simp [Small.bary,Fin.sum_univ_succ,I]

assert_kernel_only small_tetra
end Zakharov
