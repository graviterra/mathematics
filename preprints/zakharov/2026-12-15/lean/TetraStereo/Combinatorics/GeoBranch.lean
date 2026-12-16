import TetraStereo.Combinatorics.GeoChildren
import TetraStereo.Combinatorics.WidePin

/-! # Converting the exceptional triangle to four patches with a parent row -/
namespace Zakharov.Family
open Plane Specialize Finset
open scoped Classical
variable {n : ℕ} {f : Family 5 n}

structure Branch (B : Base f 2) where
  S : Fin 4 → Support (Fin n)
  P : Support (Fin n)
  z : Row (Fin n)
  T : Fin 4 → Row (Fin n)
  U : Fin 4 → Row (Fin n)
  tri : Triangle (B.b 0) (B.b 1)
  s0 : S 0 = fun i => B.b 0 i = 0
  s1 : S 1 = fun i => B.b 0 i + B.b 1 i = 2
  pp : P = fun i => B.b 1 i = 0
  m0 : 5 ≤ mass (fun i => B.b 0 i = 0 ∧ B.b 1 i = 0)
  m2 : 5 ≤ mass (fun i => B.b 0 i = 2 ∧ B.b 1 i = 0)
  hz : f.data P z
  nz : ¬Span (layers B.b) P z
  sub : ∀ g : Fin 4, 2 ≤ g → ∀ i, S g i → P i
  child : ∀ g : Fin 4, 2 ≤ g → T g = z
  gain : ∀ g, f.data (S g) (T g) ∧ f.data (S g) (U g) ∧
    (g < 2 → ¬ Span (layers B.b) (S g) (T g)) ∧
    ¬ Span (extra (layers B.b) (T g)) (S g) (U g)
  cover : ∀ w : Comparison (Fin n), (∀ i, w.agrees (B.b i)) →
    (w.On P → w.agrees z) → ∃ g, w.On (S g)

theorem Base.branch (B : Base f 2) (cap : L 3 ≤ 9)
    (h : Triangle (B.b 0) (B.b 1))
    (s : Thin B (fun i => B.b 1 i = 0) (B.b 0))
    (pat : Pattern (pop (B.b 0) (B.b 1) 0 2) (pop (B.b 0) (B.b 1) 0 0)
      (pop (B.b 0) (B.b 1) 2 0) (pop (B.b 0) (B.b 1) 1 0)
      (pop (B.b 0) (B.b 1) 1 1) (pop (B.b 0) (B.b 1) 0 1)) :
    Nonempty (Branch B) := by
  let x := B.b 0
  let y := B.b 1
  let A := fun i => x i = 0
  let D := fun i => x i+y i = 2
  let P := fun i => y i = 0
  obtain ⟨i,ix,iy⟩ := h.2.1
  obtain ⟨j,jx,jy⟩ := h.2.2.1
  obtain ⟨t,tx,ty⟩ := h.2.2.2
  obtain ⟨_,m0,m2,_,m11,m01⟩ := pat
  have ag : f.TwoGain B.b A := by
    refine B.nine A y ?_ ix tx iy ty m01.ge
    intro l
    fin_cases l
    · exact ⟨0,0,fun u hu => by simpa using (show B.b 0 u = 0 from hu)⟩
    · exact ⟨1,0,fun u _ => by simp [y]⟩
  have dg : f.TwoGain B.b D := by
    have mass9 : 9 ≤ #(univ.filter fun i => D i ∧ x i = 1) := by
      rw [← m11]
      apply card_le_card
      intro i hi
      obtain ⟨hi,hj⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,by show B.b 0 i+B.b 1 i = 2 ∧ B.b 0 i = 1; omega⟩
    refine B.nine D x ?_ (a:=t) (t:=j)
      (by change B.b 0 t + B.b 1 t = 2;omega) (by change B.b 0 j+B.b 1 j = 2;omega) tx jx mass9
    intro l
    fin_cases l
    · exact ⟨1,0,fun u _ => by simp [x]⟩
    · refine ⟨-1,2,fun u hu => ?_⟩
      change x u + B.b 1 u = 2 at hu
      change B.b 1 u = -1 * x u + 2
      omega
  obtain ⟨_,_,_,_,_,z,hz,hb,hs⟩ := s.exact cap
  have nz : ¬Span (layers B.b) P z := by
    apply s.separate hb
    obtain ⟨u,_,hu,_,ez,_,_⟩ := (hs 0 (Or.inl rfl)).2
    obtain ⟨v,_,hv,_,eo,_,_⟩ := (hs 1 (Or.inr rfl)).2
    exact ⟨u,v,hu,hv,by omega⟩
  obtain ⟨c,hc,nc⟩ := s.child hz nz (hs 0 (Or.inl rfl)).1
  obtain ⟨d,hd,nd⟩ := s.child hz nz (hs 1 (Or.inr rfl)).1
  obtain ⟨a,a',ha,ha',na,na'⟩ := ag
  obtain ⟨r,r',hr,hr',nr,nr'⟩ := dg
  refine ⟨![A,D,Child P z 0,Child P z 1],P,z,![a,r,z,z],![a',r',c,d],
    h,rfl,rfl,rfl,?_,?_,hz,nz,?_,?_,?_,?_⟩
  · rw [mass_filter]; exact m0.ge
  · rw [mass_filter]; exact m2.ge
  · intro g hg; fin_cases g
    · exact False.elim (by revert hg; decide)
    · exact False.elim (by revert hg; decide)
    · exact fun _ hu => hu.1
    · exact fun _ hu => hu.1
  · intro g hg; fin_cases g
    · exact False.elim (by revert hg; decide)
    · exact False.elim (by revert hg; decide)
    · rfl
    · rfl
  · intro g; fin_cases g
    · exact ⟨ha,ha',fun _ => na,na'⟩
    · exact ⟨hr,hr',fun _ => nr,nr'⟩
    · exact ⟨restrict hz (fun _ hu => hu.1),hc,fun h => False.elim (by revert h; decide),nc⟩
    · exact ⟨restrict hz (fun _ hu => hu.1),hd,fun h => False.elim (by revert h; decide),nd⟩
  · intro w hw hwz
    rcases edge h (hw 0) (hw 1) with e|e|e
    · rcases (hwz e).integral.binary (fun l => hb _ (e l)) with he|he
      · exact ⟨2,fun i => ⟨e i,he i⟩⟩
      · exact ⟨3,fun i => ⟨e i,he i⟩⟩
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩

assert_kernel_only Base.branch
end Zakharov.Family
