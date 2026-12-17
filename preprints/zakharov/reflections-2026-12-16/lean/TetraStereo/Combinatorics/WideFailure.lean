import TetraStereo.Combinatorics.ThroughFour
import TetraStereo.Combinatorics.GeoClassPlanes
import TetraStereo.Combinatorics.GeoPlaneWeights
import TetraStereo.Combinatorics.GeoPlaneHeavy
import TetraStereo.Combinatorics.WideSecond

/-!
# The exact kind of triangle side that can still obstruct stabilization
-/
namespace Zakharov.Family
open Finset Plane Specialize
open scoped Classical
variable {n : ℕ} {f : Family 5 n}

noncomputable def mass (I : Support (Fin n)) := Fintype.card (Subtype I)
noncomputable def level (I : Support (Fin n)) (x : Row (Fin n)) (t : ℤ) := mass (fun i => I i ∧ x i = t)

theorem mass_filter (I : Support (Fin n)) [DecidablePred I] : mass I = #(univ.filter I) := by
  simp [mass,Fintype.card_subtype]

structure Thin (B : Base f 2) (I : Support (Fin n)) (x : Row (Fin n)) : Prop where
  mem : f.Global x
  linear : ∀ l, ∃ a c : ℤ, ∀ i, I i → B.b l i = a*x i+c
  range : ∀ i, I i → 0 ≤ x i ∧ x i ≤ 2
  levels : ∃ a m t, I a ∧ I m ∧ I t ∧ x a = 0 ∧ x m = 1 ∧ x t = 2
  first : ∃ r, f.data I r ∧ ¬ Span (layers B.b) I r
  missing : ¬ f.TwoGain B.b I
  middle : level I x 1 ≤ 8
  heavy : L 3 ≤ 9 → ∀ t : ℤ, 0 ≤ t → t ≤ 2 → 5 ≤ level I x t
  counts : L 3 ≤ 9 → 19 ≤ mass I ∨
    (n = 43 ∧ level I x 0 = 5 ∧ level I x 1 = 8 ∧ level I x 2 = 5)

private theorem thin_side (B : Base f 2) (I : Support (Fin n)) [DecidablePred I]
    (x : Row (Fin n)) (mem : f.Global x)
    (linear : ∀ l, ∃ a c : ℤ, ∀ i, I i → B.b l i = a*x i+c)
    (range : ∀ i, I i → 0 ≤ x i ∧ x i ≤ 2)
    {a m t : Fin n} (ha : I a) (hm : I m) (ht : I t)
    (ea : x a = 0) (em : x m = 1) (et : x t = 2)
    (weights : L 3 ≤ 9 → SideCase I x)
    (hvy : L 3 ≤ 9 → Heavy I x)
    (miss : ¬ f.TwoGain B.b I) : Thin B I x := by
  obtain ⟨r,hr,hg⟩ := f.gain_line B.b I x linear
    ⟨a,m,t,ha,hm,ht,by omega,by omega⟩
  have mid : #(univ.filter fun i => I i ∧ x i = 1) ≤ 8 := by
    by_contra! h
    exact miss (B.nine I x linear ha ht ea et h)
  refine ⟨mem,linear,range,⟨a,m,t,ha,hm,ht,ea,em,et⟩,⟨r,hr,outside hg⟩,miss,?_,?_,?_⟩
  · unfold level
    rw [mass_filter]
    exact mid
  · intro h t h0 h2
    unfold level
    rw [mass_filter]
    exact hvy h mid t h0 h2
  · intro h
    unfold level
    simp only [mass_filter]
    rcases (weights h).2 with h|h|h
    · exact Or.inl h
    · exact False.elim ((show ¬ (9:ℕ) ≤ 8 by decide) (h ▸ mid))
    · exact Or.inr h

theorem Base.thin_at (B : Base f 2) (hn : L 5 < n)
    {x y : Row (Fin n)} (fr : Frame (B.b 0) (B.b 1) x y) (h : Triangle x y)
    (hm : Midpoints x y) :
    Thin B (fun i => y i = 0) x ∨ Thin B (fun i => x i = 0) y ∨
      Thin B (fun i => x i + y i = 2) x := by
  have wt := B.triangle_weights fr h hn stable_three stable_four
    (lt_of_le_of_lt edel hn)
  have hv := B.heavy fr h hn stable_three stable_four (lt_of_le_of_lt edel hn)
  have glob (u) (hu : Form (B.b 0) (B.b 1) u) : f.Global u := by
    obtain ⟨a,c,v,hv⟩ := hu
    rw [show u = (fun i => v + ∑ l, ![a,c] l * B.b l i) by
      funext i; simp [Fin.sum_univ_two,hv]; ring]
    exact B.affine _ _
  have form (l : Fin 2) : Form x y (B.b l) := by
    fin_cases l
    · exact fr.xform
    · exact fr.yform
  let A := fun i => y i = 0
  let D := fun i => x i = 0
  let C := fun i => x i + y i = 2
  obtain ⟨i,ix,iy⟩ := h.2.1
  obtain ⟨j,jx,jy⟩ := h.2.2.1
  obtain ⟨t,tx,ty⟩ := h.2.2.2
  by_contra! no
  have a (ha : Mid x y 1 0) : f.TwoGain B.b A := by
    obtain ⟨u,ux,uy⟩ := ha
    by_contra miss
    refine no.1 (thin_side B A x (glob _ fr.uform) ?_
      (fun l _ => by have := h.1 l; omega) iy uy jy ix ux jx (fun h => (wt h).1) (fun h => (hv h).1) miss)
    intro l
    obtain ⟨p,q,c,hf⟩ := form l
    exact ⟨p,c,fun z hz => by rw [hf,show y z = 0 from hz]; ring⟩
  have b (hb : Mid x y 0 1) : f.TwoGain B.b D := by
    obtain ⟨u,ux,uy⟩ := hb
    by_contra miss
    refine no.2.1 (thin_side B D y (glob _ fr.vform) ?_
      (fun l _ => by have := h.1 l; omega) ix ux tx iy uy ty (fun h => (wt h).2.1) (fun h => (hv h).2.1) miss)
    intro l
    obtain ⟨p,q,c,hf⟩ := form l
    exact ⟨q,c,fun z hz => by rw [hf,show x z = 0 from hz]; ring⟩
  have c (hc : Mid x y 1 1) : f.TwoGain B.b C := by
    obtain ⟨u,ux,uy⟩ := hc
    by_contra miss
    refine no.2.2 (thin_side B C x (glob _ fr.uform) ?_
      (fun l _ => by have := h.1 l; omega)
      (a:=t) (m:=u) (t:=j) (by unfold C;omega) (by unfold C;omega) (by unfold C;omega)
      tx ux jx (fun h => (wt h).2.2) (fun h => (hv h).2.2) miss)
    intro l
    obtain ⟨p,q,c,hf⟩ := form l
    refine ⟨p-q,c+2*q,fun z hz => ?_⟩
    unfold C at hz
    rw [hf,show y z = 2-x z by omega]
    ring
  obtain ⟨I,hI⟩ : ∃ I, f.TwoGain B.b I :=
    hm.1.elim (fun h => ⟨_,a h⟩) (fun h => ⟨_,b h⟩)
  let choose (U : Support (Fin n)) := if f.TwoGain B.b U then U else I
  have good (U : Support (Fin n)) : f.TwoGain B.b (choose U) := by
    unfold choose
    split
    · assumption
    · exact hI
  apply hn.not_ge
  refine f.threePlanes B.b B.mem B.free ![choose A,choose D,choose C] ?_ ?_
  · intro w hw
    have hx := fr.uform.agrees (hw 0) (hw 1)
    have hy := fr.vform.agrees (hw 0) (hw 1)
    rcases full_edge h hm hx hy with ⟨ha,he⟩|⟨hb,he⟩|⟨hc,he⟩
    · refine ⟨0,?_⟩
      change w.On (choose A)
      rwa [show choose A = A by exact if_pos (a ha)]
    · refine ⟨1,?_⟩
      change w.On (choose D)
      rwa [show choose D = D by exact if_pos (b hb)]
    · refine ⟨2,?_⟩
      change w.On (choose C)
      rwa [show choose C = C by exact if_pos (c hc)]
  · intro l
    fin_cases l
    · exact good A
    · exact good D
    · exact good C

theorem Base.thin (B : Base f 2) (hn : L 5 < n) :
    ∃ I x, Thin B I x := by
  obtain ⟨x,y,fr,h,hm⟩ := B.triangle stable_three stable_four hn
  rcases B.thin_at hn fr h hm with s|s|s <;> exact ⟨_,_,s⟩

assert_kernel_only Base.thin_at
assert_kernel_only Base.thin
end Zakharov.Family
