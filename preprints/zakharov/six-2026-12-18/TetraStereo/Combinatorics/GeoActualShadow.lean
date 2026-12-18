import TetraStereo.Combinatorics.GeoActualProjection

/-!
# The remaining finite lift table implication

A shadow is an integer array of 19 or 20 rows in a listed model,
obeying point, line, plane and moment bounds, and a rank-two affine
projection onto a facet with the stated weights. It does not mention
stabilization, families, limits or primes.
-/
namespace Zakharov.Family
open Finset Face
open scoped Classical

variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {a b c d : I}

def tally (Z : Fin n → Site) (q : Site) :=
  #(univ.filter fun i => Z i = q)

def table (Z : Fin n → Site) (a b c d : I) : Facet :=
  ⟨tally Z (vertex a),tally Z (along a b),tally Z (along b a),tally Z (vertex b),
   tally Z (along a c),tally Z (center d),tally Z (along b c),tally Z (along c a),
   tally Z (along c b),tally Z (vertex c)⟩

def Shadow (t : Facet) :=
  t.Bounded ∧ ∃ m : ℕ, 19 ≤ m ∧ m ≤ 20 ∧ t.mass = m ∧
    ∃ sites ∈ Ten.models, ∃ Y : Configuration (Fin m) 3, (∀ i, Y i ∈ sites) ∧
    CutRules Y ∧ ∃ Z : Fin m → Site, ∃ a b c d, Distinct a b c d ∧
      (∀ i, ∑ j, (Z i j).val = 3) ∧ (∀ i, Z i d = 0) ∧
      (∀ j, Generated Y (fun _ => True) (fun i => tetraCoord Z i j)) ∧
      Full ![fun i => tetraCoord Z i a, fun i => tetraCoord Z i b] ∧ t = table Z a b c d

noncomputable def Tetra.z (P : Tetra B) (d : I) : Fin (mass (facet P.c d)) → Site :=
  fun i => P.c (inc (facet P.c d) i)

theorem Tetra.tally_eq (P : Tetra B) (q : Site) (h : q d = 0) :
    tally (P.z d) q = (P.weight q).val := by
  let S := facet P.c d
  change #(univ.filter fun i => P.c (inc S i) = q) = #(univ.filter fun i => P.c i = q)
  apply card_bij (fun i _ => inc S i)
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => (inc S).injective h
  · intro j hj
    have he := (mem_filter.mp hj).2
    have hm : S j := by change P.c j d = 0; rw [he,h]
    exact ⟨Fintype.equivFin (Subtype S) ⟨j,hm⟩,mem_filter.mpr
      ⟨mem_univ _,by simpa only [inc_equiv] using he⟩,inc_equiv S j hm⟩

theorem Tetra.table_eq (P : Tetra B) (hd : Distinct a b c d) :
    P.counts.face a b c d = table (P.z d) a b c d := by
  obtain ⟨_,_,ha,_,hb,hc⟩ := hd
  unfold table
  rw [P.tally_eq (vertex a) (by simp [vertex,ha.symm]),
    P.tally_eq (along a b) (by simp [along,ha.symm,hb.symm]),
    P.tally_eq (along b a) (by simp [along,ha.symm,hb.symm]),
    P.tally_eq (vertex b) (by simp [vertex,hb.symm]),
    P.tally_eq (along a c) (by simp [along,ha.symm,hc.symm]),
    P.tally_eq (center d) (by simp [center]),
    P.tally_eq (along b c) (by simp [along,hb.symm,hc.symm]),
    P.tally_eq (along c a) (by simp [along,ha.symm,hc.symm]),
    P.tally_eq (along c b) (by simp [along,hb.symm,hc.symm]),
    P.tally_eq (vertex c) (by simp [vertex,hc.symm])]
  rfl

theorem Tetra.shadow (P : Tetra B) (h : SolidClassification)
    (hp : Cover.Pulls B P.coord) (hd : Distinct a b c d) (hn : L 5 < n)
    (lo : 19 ≤ (P.counts.face a b c d).mass) (bad : ¬ f.TwoGain B.b (facet P.c d)) :
    Shadow (P.counts.face a b c d) := by
  have hi : (P.counts.face a b c d).mass ≤ 20 := by
    by_contra! big
    exact bad (P.facet_gain21 h hp hd hn big)
  rw [P.face_mass hd] at lo hi
  obtain ⟨s,hs,Y,mem,rules,gen⟩ := (P.rank_three h hp hd hn lo bad).model h
  refine ⟨Actual.bounded _ _ _ _ _,_,lo,hi,P.face_mass hd,s,hs,Y,mem,rules,P.z d,a,b,c,d,hd,
    fun i => P.total _,fun i => inc_mem (facet P.c d) i,gen,?_,P.table_eq hd⟩
  have eq : ![fun i => tetraCoord (P.z d) i a,fun i => tetraCoord (P.z d) i b] =
      fun k i => P.axes a b k (inc (facet P.c d) i) := by
    funext k i
    fin_cases k <;> rfl
  rw [eq]
  exact P.axis_rank h hp hd lo

theorem Base.unlisted_shadow (B : Base f 3) (h : SolidClassification)
    (hn : L 5 < n) (fit : Ten.Fits (fun i j => B.b j i) Ten.model7) :
    ∃ P : Tetra B, Cover.Pulls B P.coord ∧ ∃ a b c d, Distinct a b c d ∧
      19 ≤ (P.counts.face a b c d).mass ∧ ¬ (P.counts.face a b c d).Listed ∧
      (Shadow (P.counts.face a b c d) ∨ f.TwoGain B.b (facet P.c d)) := by
  obtain ⟨P,hp,a,b,c,d,hd,lo,bad⟩ := B.unlisted h (lt_of_le_of_lt edel hn) fit
  exact ⟨P,hp,a,b,c,d,hd,lo,bad,or_iff_not_imp_right.mpr (P.shadow h hp hd hn lo)⟩

assert_kernel_only Tetra.table_eq
assert_kernel_only Tetra.shadow
assert_kernel_only Base.unlisted_shadow
end Zakharov.Family
