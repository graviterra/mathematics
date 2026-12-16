import TetraStereo.Combinatorics.ShortExactFourTickets

/-!
# Excluding a saturated 21-label tetrahedron at one prime

Use the incidence argument of GeoSmallTetra. The face moment is
taken directly on the compressed prime-field restriction and the
point and segment estimates come from the same fixed chart.
-/
namespace Zakharov.Transport.Four
open Finset Family Face Small Last
open scoped Classical

variable {Y : Array21} {a b c d : I} {B : Fin 3 → Row (Fin 21)}

def FaceMoments (B : Fin 3 → Row (Fin 21)) (Y : Array21) :=
  ∀ (S : Finset (Fin 21)) (v : Fin 2 → Row (Fin 21)),
    (∀ j, Generated (fun i k => v k i) (fun i => i ∈ S) (B j)) →
    S.card = 9 → ∀ a, (3:ℤ) ∣ ∑ i ∈ S, Y i a

def Pulls (B : Fin 3 → Row (Fin 21)) (Y : Array21) :=
  ∀ l, Generated Y (fun _ => True) (B l)

variable (hg : Cuts B)
include hg
theorem center_cap (hp : Pulls B Y) (d : I) : (weights Y).o d ≤ 2 := by
  have bound : #(univ.filter fun i => Y i = ctr d) ≤ 2 := by
    rw [← L_one]
    refine hg (r:=0) (by decide) _ (fun l => Fin.elim0 l) ?_
    intro l
    obtain ⟨u,v,hu,R,hR⟩ := hp l
    refine ⟨u,v + ∑ t, R t * ctr d t,hu,0,fun i hi => ?_⟩
    rw [hR i trivial,(mem_filter.mp hi).2]
    simp
  simpa [weights,entry,sum_boole] using bound

theorem segment_cap (hp : Pulls B Y) (mem : InChart Y) (hd : Distinct a b c d) :
    #(segment Y a d) ≤ 4 := by
  rw [← L_two]
  apply hg (r:=1) (by decide) _ (fun _ i => Y i b)
  intro l
  obtain ⟨u,v,hu,R,hR⟩ := hp l
  refine ⟨u,v+R a+2*R c,hu,fun _ => R b-R c,fun i hi => ?_⟩
  obtain ⟨h0,h1⟩ := (mem_filter.mp hi).2
  have hc : Y i c = 2 - Y i b := by have := bary_sum mem hd i; omega
  rw [hR i trivial,order_sum hd,Fin.sum_univ_one,h0,h1,hc]
  ring

theorem face_cap (h : FaceMoments B Y) (hp : Pulls B Y) (mem : InChart Y)
    (hd : Distinct a b c d) :
    #(side Y d) ≤ 9 ∧ (#(side Y d) = 9 → (3:ℤ) ∣ ∑ i ∈ side Y d, Y i a) := by
  let v : Fin 2 → Row (Fin 21) := ![fun i => Y i a,fun i => Y i b]
  have gen (l) : Generated (fun i j => v j i) (fun i => i ∈ side Y d) (B l) := by
    obtain ⟨u,r,hu,R,hR⟩ := hp l
    refine ⟨u,r+3*R c,hu,![R a-R c,R b-R c],fun i hi => ?_⟩
    have h0 := (mem_filter.mp hi).2
    have hc : Y i c = 3 - Y i a - Y i b := by have := bary_sum mem hd i; omega
    rw [hR i trivial,order_sum hd,h0,hc,Fin.sum_univ_two]
    simp only [v,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring

  exact ⟨(hg (r:=2) le_rfl _ v gen).trans three_exact.le,fun size => h _ v gen size a⟩

theorem check (h : FaceMoments B Y) (hp : Pulls B Y) (mem : InChart Y)
    (hd : Distinct a b c d) :
    let W := weights Y
    (W.F a b c d).mass ≤ 9 ∧ W.x b a + W.x c a + W.o d ≤ 4 ∧
      (#(side Y d) = 9 → Coord (W.x a b) (W.x b a) (W.x a c) (W.x c a) (W.o d)) := by
  obtain ⟨m,t,s,_⟩ := count mem hd
  obtain ⟨le,h9⟩ := face_cap hg h hp mem hd
  refine ⟨m.trans_le le,t.trans_le (segment_cap hg hp mem hd),fun mass => ?_⟩
  have div := h9 mass
  rw [← s] at div
  unfold moment at div
  unfold Coord
  omega

theorem contradiction21 (h : FaceMoments B Y) (hp : Pulls B Y) (mem : InChart Y) : False := by
  apply Weights.impossible (W:=weights Y)
  refine ⟨center_cap hg hp,?_,fun _ _ _ _ hd => (count mem hd).2.2.2⟩
  intro a b c d hd
  have h2 : Distinct b a c d := by unfold Distinct at *; grind
  have h3 : Distinct c a b d := by unfold Distinct at *; grind
  obtain ⟨cap,l1,ha⟩ := check hg h hp mem hd
  obtain ⟨_,l2,hb⟩ := check hg h hp mem h2
  have l3 := (check hg h hp mem h3).2.1
  refine ⟨cap,l1,l2,l3,fun eq => ?_⟩
  have e := (count mem hd).1.symm.trans eq
  exact ⟨ha e,hb e⟩

assert_kernel_only contradiction21

end Zakharov.Transport.Four
