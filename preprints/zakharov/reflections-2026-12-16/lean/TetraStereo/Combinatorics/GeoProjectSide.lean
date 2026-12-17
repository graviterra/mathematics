import TetraStereo.Combinatorics.GeoProjectCounts

/-!
# Every projected side must gain a row over a spatial base

A deficient side would compress to rank two. The central level then
has at most eight labels and the side must split into two nines.
The other two sides have twenty-one labels, forcing two gains. Four
patches, at least one full, now suffice for simultaneous lifting.
-/
namespace Zakharov.Family
open Finset Plane
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {x y : Row (Fin n)}

private theorem split_side (B : Base f 3) (cap : L 3 ≤ 9) (hn : L 5 < n)
    (hx : f.Global x) (hy : f.Global y) (ht : Triangle x y)
    (miss : ¬f.PatchGain B.b (fun i => y i = 0)) :
    let I := fun i => y i = 0
    mass (fun i => x i = 0) = 21 ∧ mass (fun i => x i+y i=2) = 21 ∧
    ∃ z, f.data I z ∧ (∀ i, I i → z i = 0 ∨ z i = 1) ∧
      ∀ t : ℤ, t = 0 ∨ t = 1 → f.PatchGain B.b (Child I z t) := by
  let I := fun i => y i = 0
  obtain ⟨a,ax,ay⟩ := ht.2.1
  obtain ⟨b,bx,by'⟩ := ht.2.2.1
  obtain ⟨d,dx,dy⟩ := ht.2.2.2
  have flat : ∀ i, I i → y i = 0 := fun _ hi => hi
  have away : ∃ i, y i ≠ 0 := ⟨d,by omega⟩
  have pos : 0 < mass I := by
    rw [mass_filter]
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ay⟩⟩
  obtain ⟨g,he⟩ := cut_at hy flat away pos
  obtain ⟨k,⟨D⟩⟩ := g.integral_base ⟨0,pos⟩
  have high : k < 3 := lt_of_not_ge fun h => miss
    (rank_cut_gain D he (B.span_total hy) flat away h)
  let X : Row (Fin (mass I)) := fun i => x (inc I i)
  have hX : g.Global X := by
    unfold Global
    rw [he]
    exact (f.patch_global I x).mpr (restrict hx (fun _ _ => trivial))
  obtain ⟨m0,cases⟩ := project_counts cap hn hx hy ht
  have counts (q : ℤ) : #(univ.filter fun i => X i = q) = level I x q := inc_count I x q
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(univ.filter fun i => X i = 1) by
    rw [counts]; exact lt_of_lt_of_le (by decide) m0)
  have mid := (mem_filter.mp hj).2
  letI : DecidablePred I := fun i => Classical.propDecidable (I i)
  let e : Subtype I ≃ Fin (mass I) := Fintype.equivFin (Subtype I)
  have rev (u : Fin n) (hu : I u) : inc I (e ⟨u,hu⟩) = u := inc_equiv I u hu
  have lo : X (e ⟨a,ay⟩) = 0 := by unfold X; rw [rev];exact ax
  have hi : X (e ⟨b,by'⟩) = 2 := by unfold X; rw [rev];exact bx
  have low := D.lower_two hX (i:=e ⟨a,ay⟩) (j:=j) (t:=e ⟨b,by'⟩) (by omega) (by omega)
  obtain rfl : k = 2 := by omega
  have small := D.middle8 hX lo mid hi
  rw [counts] at small
  obtain ⟨⟨h0,h2⟩,rest⟩ := cases small
  have range (i) : 0 ≤ X i ∧ X i ≤ 2 := by
    have := ht.1 (inc I i)
    unfold X
    omega
  have heavy (q : ℤ) (l : 0 ≤ q) (u : q ≤ 2) : L 2 < #(univ.filter fun i => X i = q) := by
    rw [L_two,counts]
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl|rfl|rfl
    · exact h0
    · exact m0
    · exact h2
  obtain ⟨r,hr,i,j,ne,two⟩ := D.bands_of_mass stable_two hX range heavy
  have bound := g.two_levels stable_three hr ne two
  obtain ⟨l0,l1,l2,pa,pb⟩ := rest (by change mass I ≤ 18;omega)
  obtain ⟨Z,hZ,hb,hs⟩ := D.exception hX range ((counts _).trans l0)
    ((counts _).trans l1) ((counts _).trans l2) cap
  unfold Global at hZ
  rw [he] at hZ
  obtain ⟨z,hz,ez⟩ := f.patch_extend I hZ
  refine ⟨pa,pb,z,hz,?_,?_⟩
  · intro u hu
    have e' := ez (e ⟨u,hu⟩)
    rw [rev] at e'
    rw [e']
    exact hb _
  · intro t ht'
    refine B.child_gain D he hz ?_ ?_
    · rw [← inc_count]
      simp only [ez]
      exact (hs t ht').1
    · obtain ⟨v,_,ev,_⟩ := (hs (1-t) (by omega)).2
      exact ⟨inc I v,inc_mem I v,by rw [ez,ev];omega⟩

theorem Base.project_agrees (B : Base f 3) {w : Comparison (Fin n)}
    (hw : ∀ l, w.agrees (B.b l)) (hx : f.Global x) : w.agrees x := by
  obtain ⟨c,a,ha⟩ := B.span x hx
  have generated : Generated (fun i j => B.b j i) (fun _ => True) x :=
    ⟨1,c,one_ne_zero,a,fun i _ => by rw [one_mul,ha]⟩
  exact generated.agrees (fun _ => trivial) hw

theorem Base.project_side (B : Base f 3) (models : SolidClassification) (hn : L 5 < n)
    (hx : f.Global x) (hy : f.Global y) (ht : Triangle x y) :
    f.PatchGain B.b (fun i => y i = 0) := by
  by_contra miss
  let I := fun i => y i = 0
  let A := fun i => x i = 0
  let D := fun i => x i + y i = 2
  obtain ⟨ma,md,z,hz,hb,chs⟩ := split_side B (three_eq models).le hn hx hy ht miss
  obtain ⟨i,ix,iy⟩ := ht.2.1
  obtain ⟨j,jx,_⟩ := ht.2.2.1
  have hxy : f.Global (fun i => x i+y i) := by simpa [Global] using linear hx hy 1 1
  have ag : f.TwoGain B.b A := B.level21 models hx (c:=0) (fun _ hi => hi) ⟨j,by omega⟩ ma
  have dg : f.TwoGain B.b D := B.level21 models hxy (c:=2) (fun _ hi => hi)
    ⟨i,by omega⟩ md
  have gz : Generated (fun i k => B.b k i) I z := by
    by_contra bad
    exact miss ⟨z,hz,bad⟩
  apply hn.not_ge
  refine f.fourPatches B.b B.mem B.free ![A,D,Child I z 0,Child I z 1] ?_ ?_ ⟨0,ag⟩
  · intro w hw
    rcases edge ht (B.project_agrees hw hx) (B.project_agrees hw hy) with h|h|h
    · rcases (gz.agrees (w:=w) h hw).integral.binary (fun l => hb _ (h l)) with e|e
      · exact ⟨2,fun l => ⟨h l,e l⟩⟩
      · exact ⟨3,fun l => ⟨h l,e l⟩⟩
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · intro l hl
    fin_cases l
    · exact (hl ag).elim
    · exact (hl dg).elim
    · exact chs 0 (Or.inl rfl)
    · exact chs 1 (Or.inr rfl)

assert_kernel_only Base.project_side
end Zakharov.Family
