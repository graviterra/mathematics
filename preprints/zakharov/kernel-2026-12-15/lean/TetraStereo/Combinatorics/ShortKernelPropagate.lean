import TetraStereo.Combinatorics.ShortLastSix
import TetraStereo.Combinatorics.ShortKernelSlope
import TetraStereo.Combinatorics.ShortKernelAnchor

/-!
# From local centered lines to one affine reading

Three labels at each occupied site determine the two transverse slopes
and the constant there. Every edge site connects two face centers, so
all slopes agree. The midpoint equations determine the remaining affine
reading on the three chart coordinates.
-/
namespace Zakharov.Last
open Family Cover Finset
open scoped Classical
variable {p : ℕ}

def OnSite (C : ChartLift p 48) (v : Fin 48 → ZMod p) (a : Ten.Point)
    (c : ZMod p) (u : Fin 2 → ZMod p) : Prop :=
  ∀ i, C.Y i = a → v i = c + ∑ j, u j * C.Z i j

variable [Fact p.Prime]

private theorem extend_pair : ∀ i j : Face.I, i ≠ j → ∃ k l, Face.Distinct i j k l := by
  unfold Face.Distinct
  decide +kernel

private theorem extend_one : ∀ i : Face.I, ∃ j k l, Face.Distinct i j k l := by
  unfold Face.Distinct
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem table : Ten.model7.all (fun a => decide
    ((∃ i, a = Tetra.tail (vertex i)) ∨ (∃ i j, i ≠ j ∧ a = Tetra.tail (along i j)) ∨
      (∃ i, a = Tetra.tail (center i)))) = true := by
  decide +kernel

omit [Fact p.Prime] in
private theorem occupied (C : ChartLift p 48)
    (empty : ∀ i, pop C.Y (Tetra.tail (vertex i)) = 0) (x : Fin 48) :
    (∃ i j, i ≠ j ∧ C.Y x = Tetra.tail (along i j)) ∨
      (∃ i, C.Y x = Tetra.tail (center i)) := by
  rcases of_decide_eq_true (List.all_eq_true.mp table _ (C.mem x)) with ⟨i,e⟩|h
  · have pos : 0 < pop C.Y (Tetra.tail (vertex i)) :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact (pos.ne' (empty i)).elim
  · exact h

private theorem agree {C : ChartLift p 48} {v : Fin 48 → ZMod p} {a : Ten.Point}
    {c d : ZMod p} {u w : Fin 2 → ZMod p} (m : pop C.Y a = 3)
    (hc : OnSite C v a c u) (hd : OnSite C v a d w) : u = w ∧ c = d :=
  slope C.hollow m (fun i e => (hc i e).symm.trans (hd i e))

theorem propagate (hp : 2^1048576 < p) (h4 : L 4 = 21)
    (C : ChartLift p 48) (v : Fin 48 → ZMod p)
    (sites : ∀ i j k l : Face.I, Face.Distinct i j k l →
      ∃ r s t : ZMod p, ∃ u : Fin 2 → ZMod p,
        OnSite C v (Tetra.tail (along i j)) r u ∧ OnSite C v (Tetra.tail (center l)) s u ∧
        OnSite C v (Tetra.tail (along k j)) t u ∧ r+t=2*s) :
    v ∈ LinearMap.range (ShortDimension.ev (fun i =>
      (Fin.append (C.Z i) (fun j => (C.Y i j : ZMod p)) : Fin 5 → ZMod p))) := by
  have mass := @triangle_model 48 C.Y C.b C.flats C.pull C.mem rfl h4.le (C.line hp)
  have h3 : 3 < p := (show 3 < (2:ℕ)^2 by decide).trans_le
    ((power (by decide : 2 ≤ 1048576)).trans hp.le)
  clear hp
  have blank (i) : pop C.Y (Tetra.tail (vertex i)) = 0 := by
    obtain ⟨j,k,l,hd⟩ := extend_one i
    exact (mass hd).1
  have edge (i j) (hne : i ≠ j) : pop C.Y (Tetra.tail (along i j)) = 3 := by
    obtain ⟨k,l,hd⟩ := extend_pair i j hne
    exact (mass hd).2.1
  have middle (i) : pop C.Y (Tetra.tail (center i)) = 3 := by
    obtain ⟨j,k,l,hd⟩ := extend_one i
    exact (mass hd).2.2
  have ends (i j) : ∃ r u, i ≠ j → OnSite C v (Tetra.tail (along i j)) r u := by
    by_cases eq : i = j
    · exact ⟨0,0,fun h => (h eq).elim⟩
    obtain ⟨k,l,hd⟩ := extend_pair i j eq
    obtain ⟨r,_,_,u,hr,_⟩ := sites i j k l hd
    exact ⟨r,u,fun _ => hr⟩
  have centers (l) : ∃ s u, OnSite C v (Tetra.tail (center l)) s u := by
    obtain ⟨i,j,k,hd⟩ := extend_one l
    obtain ⟨_,s,_,u,_,hs,_⟩ := sites i j k l (by unfold Face.Distinct at *; grind)
    exact ⟨s,u,hs⟩
  choose R U hR using ends
  choose S V hS using centers
  have transfer (i j k l) (hd : Face.Distinct i j k l) :
      U i j = V l ∧ R i j + R k j = 2 * S l := by
    obtain ⟨r,s,t,u,hr,hs,ht,eq⟩ := sites i j k l hd
    obtain ⟨ur,er⟩ := agree (edge i j hd.1) (hR i j hd.1) hr
    obtain ⟨us,es⟩ := agree (middle l) (hS l) hs
    have kn : k ≠ j := hd.2.2.2.1.symm
    obtain ⟨_,et⟩ := agree (edge k j kn) (hR k j kn) ht
    exact ⟨ur.trans us.symm,by rw [er,et,es,eq]⟩
  have common (l) : V l = V 0 := by
    by_cases h : l = 0
    · rw [h]
    obtain ⟨i,j,hd⟩ := extend_pair l 0 h
    exact (transfer i j 0 l (by unfold Face.Distinct at *; grind)).1.symm.trans
      (transfer i j l 0 (by unfold Face.Distinct at *; grind)).1
  have same (i j) (h : i ≠ j) : U i j = V 0 := by
    obtain ⟨k,l,hd⟩ := extend_pair i j h
    exact (transfer i j k l hd).1.trans (common l)
  obtain ⟨c,w,ew,sw⟩ := anchor_affine h3 R S (fun i j k l h => (transfer i j k l h).2)
  refine ⟨(c,Fin.append (V 0) w),?_⟩
  funext x
  change c + (∑ j : Fin (2+3), (Fin.append (V 0) w : Fin 5 → ZMod p) j *
    (Fin.append (C.Z x) (fun t => (C.Y x t : ZMod p)) : Fin 5 → ZMod p) j) = v x
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rcases occupied C blank x with ⟨i,j,h,e⟩|⟨i,e⟩
  · rw [hR i j h x e,same i j h,ew i j h,e]
    ring
  · rw [hS i x e,common i,sw i,e]
    ring

assert_kernel_only propagate
end Zakharov.Last
