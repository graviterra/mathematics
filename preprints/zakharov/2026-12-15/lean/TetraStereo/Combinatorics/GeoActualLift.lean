import TetraStereo.Combinatorics.GeoActualGain
import TetraStereo.Combinatorics.GeoActualTriangle

/-!
# A deficient large facet is a genuine rank-three lift

On compression along its normal a facet with at least 19 labels has
rank at least three. A fourth independent row on the cut would force
two gains on the facet. Thus the restricted family has exactly three
base rows and cannot project integrally to a hollow polygon.
-/
namespace Zakharov.Family
open Face
variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {a b c d : I}

theorem rank19 (h : SolidClassification) {m k : ℕ}
    (size : 19 ≤ m) {g : Family 4 m} (D : Base g k) : 3 ≤ k := by
  letI : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin];omega)
  have lo := D.positive
  by_contra! low
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · obtain ⟨r,hr,i,j,ne,he⟩ := D.segment
    have := g.two_levels stable_three hr ne he
    rw [three_eq h] at this
    omega
  · have := plane18 h g D.b D.mem D.free D.hollow
    omega

theorem Tetra.lift_coords (P : Tetra B) {g : Family 4 (mass (facet P.c d))}
    (D : Base g 3) (he : g.data = (f.subfamily (inc (facet P.c d))).data) (j : I) :
    Generated (fun i k => D.b k i) (fun _ => True)
      (fun i => tetraCoord P.c (inc (facet P.c d) i) j) := by
  let S := facet P.c d
  obtain ⟨m,c,hm,t,ht⟩ := P.forward j
  let v := fun i => c + ∑ l, t l * B.b l i
  have gv : g.Global (fun i => v (inc S i)) := by
    unfold Global
    rw [he]
    exact (f.patch_global S v).mpr (restrict (B.affine t c) (fun _ _ => trivial))
  obtain ⟨r,u,hu⟩ := D.span _ gv
  exact ⟨m,r,hm,u,fun i _ => (ht _ trivial).trans (hu i)⟩

def Tetra.Lift (P : Tetra B) (d : I) :=
  let S := facet P.c d
  ∃ g : Family 4 (mass S), ∃ D : Base g 3, g.data = (f.subfamily (inc S)).data ∧
    ¬ Projects D.b ∧ Ten.Covered (fun i k => D.b k i) ∧
    ∀ j : I, Generated (fun i k => D.b k i) (fun _ => True)
      (fun i => tetraCoord P.c (inc S i) j)

theorem Tetra.rank_three (P : Tetra B) (h : SolidClassification)
    (hp : Cover.Pulls B P.coord) (hd : Distinct a b c d) (hn : L 5 < n)
    (size : 19 ≤ mass (facet P.c d)) (bad : ¬ f.TwoGain B.b (facet P.c d)) :
    P.Lift d := by
  letI : Nontrivial (Fin (mass (facet P.c d))) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin];omega)
  obtain ⟨v,hv,flat,away⟩ := P.normal hp hd hn
  obtain ⟨g,he⟩ := cut_at (d:=4) hv flat away (by omega)
  obtain ⟨k,⟨D⟩⟩ := g.integral_base ⟨0,by omega⟩
  have low := rank19 h size D
  have high : k ≤ 3 := le_of_not_gt (fun hi =>
    bad (rank_cut_two D he (B.span_total hv) flat away hi))
  obtain rfl : k = 3 := le_antisymm high low
  have no : ¬ Projects D.b := by
    intro p
    obtain ⟨z,hz,hf,ho⟩ := D.project p
    have := plane18 h g z hz hf ho
    omega
  exact ⟨g,D,he,no,(h D.b D.free.full D.hollow (D.four_sites (by omega))).resolve_left no,P.lift_coords D he⟩

theorem Base.unlisted_lift (B : Base f 3) (h : SolidClassification)
    (hn : L 5 < n) (fit : Ten.Fits (fun i j => B.b j i) Ten.model7) :
    ∃ P : Tetra B, Cover.Pulls B P.coord ∧ ∃ a b c d, Face.Distinct a b c d ∧
      ¬ (P.counts.face a b c d).Listed ∧
      (P.counts.face a b c d).mass = mass (facet P.c d) ∧
      19 ≤ mass (facet P.c d) ∧ mass (facet P.c d) ≤ L 4 ∧
      ((mass (facet P.c d) ≤ 20 ∧ P.Lift d) ∨ f.TwoGain B.b (facet P.c d)) := by
  obtain ⟨P,hp,a,b,c,d,hd,bad,eq,lo,hi,alt⟩ := B.unlisted_small h hn fit
  refine ⟨P,hp,a,b,c,d,hd,bad,eq,lo,hi,?_⟩
  by_cases done : f.TwoGain B.b (facet P.c d)
  · exact Or.inr done
  exact Or.inl ⟨alt.resolve_right done,P.rank_three h hp hd hn lo done⟩

assert_kernel_only rank19
assert_kernel_only Tetra.lift_coords
assert_kernel_only Tetra.rank_three
assert_kernel_only Base.unlisted_lift
end Zakharov.Family
