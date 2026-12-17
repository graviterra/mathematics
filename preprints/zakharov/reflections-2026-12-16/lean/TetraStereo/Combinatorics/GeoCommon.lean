import TetraStereo.Combinatorics.GeoCommonFrame
import TetraStereo.Combinatorics.GeoCorner

/-!
# Separation of the binary splitter from the two neighboring planes

Each of the two lower corners fixes the common affine direction modulo
the base. The same normalization at the top corner works on both sides.
All labels lie on the edges, so a common modular extension would yield a
global bounded row extending a nonzero multiple of the splitter.
-/
namespace Zakharov.Family
open Finset Filter Specialize Specialize.Triple Common
open scoped Classical
variable {n : ℕ} {f : Family 5 n}

private theorem merge (B : Base f 2) (A D P : Support (Fin n)) (z : Row (Fin n))
    {t : Fin n} (cover : ∀ i, P i ∨ A i ∨ D i) (base : ∀ i, P i → B.b 1 i = 0)
    (nz : ¬ Span (layers B.b) P z)
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (r s : Row (Fin n))
    (many : ∀ᶠ j in (u : Filter ℕ), ∃ W : Fin n → ZMod (f.p j),
      FieldRow (f.X j) W ∧ (∀ i, P i → W i = z i) ∧
      (∀ i, A i → (a:ZMod (f.p j)) * (2*W i - B.b 1 i * W t) = r i) ∧
      (∀ i, D i → (b:ZMod (f.p j)) * (2*W i - B.b 1 i * W t) = s i)) :
    False := by
  let R (i) : ℤ := if P i then 2*a*b*z i else if A i then b*r i else a*s i
  have hglobal : f.Global R := by
    apply (f.affine _ _).mpr
    refine (many.and ((f.affine _ _).mp (B.mem 1))).mono ?_
    rintro j ⟨⟨W,hW,hP,hA,hD⟩,c,v,hv⟩
    have hy : FieldRow (f.X j) (fun i => (B.b 1 i : ZMod (f.p j))) :=
      ⟨c,v,fun i => hv i trivial⟩
    obtain ⟨q,w,hw⟩ := hW.linear hy ((2:ZMod (f.p j))*a*b) (-(a*b*W t))
    refine ⟨q,w,?_⟩
    intro i _
    rw [← hw i]
    by_cases hp : P i
    · simp [R,hp,base i hp,hP i hp]
    by_cases hi : A i
    · simp only [R,if_neg hp,if_pos hi,Int.cast_mul,← hA i hi]
      ring
    · have hd := ((cover i).resolve_left hp).resolve_left hi
      simp only [R,if_neg hp,if_neg hi,Int.cast_mul,← hD i hd]
      ring
  obtain ⟨c,w,hw⟩ := B.span R hglobal
  apply nz
  refine ⟨2*a*b,mul_ne_zero (mul_ne_zero (by decide) ha) hb,fun l => l.elim c w,?_⟩
  intro i hi
  simpa [R,hi,Fintype.sum_option,layers,extra] using hw i

theorem Base.separated (B : Base f 2) (h : Plane.Triangle (B.b 0) (B.b 1))
    (S : Fin 4 → Support (Fin n)) (P : Support (Fin n)) (z : Row (Fin n))
    (T U : Fin 4 → Row (Fin n))
    (ha : S 0 = fun i => B.b 0 i = 0)
    (hb : S 1 = fun i => B.b 0 i + B.b 1 i = 2)
    (hp : P = fun i => B.b 1 i = 0)
    (m₀ : 5 ≤ mass (fun i => B.b 0 i = 0 ∧ B.b 1 i = 0))
    (m₂ : 5 ≤ mass (fun i => B.b 0 i = 2 ∧ B.b 1 i = 0))
    (nz : ¬ Span (layers B.b) P z)
    (mem : ∀ g : Fin 4, g < 2 → f.data (S g) (T g) ∧ f.data (S g) (U g)) :
    f.FlagSeparated B.b S P z T U := by
  let J (q : ℤ) := fun i => B.b 0 i = q ∧ B.b 1 i = 0
  have flat (q : ℤ) (i j) (hi : J q i) (hj : J q j) (l : Fin 2) : B.b l i = B.b l j := by
    fin_cases l
    · exact hi.1.trans hj.1.symm
    · exact hi.2.trans hj.2.symm
  have left (i) (hi : J 0 i) : S 0 i := by rw [ha]; exact hi.1
  have right (i) (hi : J 2 i) : S 1 i := by rw [hb]; simp [hi.1,hi.2]
  have low (q i) (hi : J q i) : P i := by rw [hp]; exact hi.2
  have conv (i) (hi : P i) : B.b 1 i = 0 := by rw [hp] at hi; exact hi
  obtain ⟨o,ox,oy⟩ := h.2.1
  obtain ⟨p,px,py⟩ := h.2.2.1
  obtain ⟨t,tx,ty⟩ := h.2.2.2
  have at₀ : S 0 t := by rw [ha]; exact tx
  have at₂ : S 1 t := by rw [hb]; simp [tx,ty]
  have line₀ (i) (hi : S 0 i) : B.b 0 i = B.b 0 o + 0*B.b 1 i := by
    rw [ha] at hi
    simpa [ox] using hi
  have line₂ (i) (hi : S 1 i) : B.b 0 i = B.b 0 p + (-1)*B.b 1 i := by
    rw [hb] at hi
    change B.b 0 i + B.b 1 i = 2 at hi
    omega
  have cover (i) : P i ∨ S 0 i ∨ S 1 i := by
    rw [hp,ha,hb]
    have := h.1 i
    change B.b 1 i = 0 ∨ B.b 0 i = 0 ∨ B.b 0 i + B.b 1 i = 2
    omega
  unfold FlagSeparated
  apply Ultrafilter.eventually_not.mpr
  intro bad
  obtain ⟨a,r,na,hr,ra⟩ := corner_row (z:=z) B left (mem 0 (by decide)).1
    (mem 0 (by decide)).2 (bad.mono (fun j hj => by
      obtain ⟨W,_,hw,hm⟩ := hj
      exact ⟨W,fun i hi => hw i (low _ i hi),hm 0 (by decide)⟩))
  obtain ⟨b,s,nb,hs,sb⟩ := corner_row (z:=z) B right (mem 1 (by decide)).1
    (mem 1 (by decide)).2 (bad.mono (fun j hj => by
      obtain ⟨W,_,hw,hm⟩ := hj
      exact ⟨W,fun i hi => hw i (low _ i hi),hm 1 (by decide)⟩))
  have L := centered (J:=J 0) (A:=S 0) B (o:=o) ⟨ox,oy⟩ oy ty at₀ 0 line₀ (B.corner _ m₀ (flat 0)) left hr ra
  have R := centered (J:=J 2) (A:=S 1) B (o:=p) ⟨px,py⟩ py ty at₂ (-1) line₂ (B.corner _ m₂ (flat 2)) right hs sb
  refine merge B (S 0) (S 1) P z (t:=t) cover conv nz na nb
    (fun i => 2*r i-B.b 1 i*r t) (fun i => 2*s i-B.b 1 i*s t) ?_
  refine (bad.and (L.and R)).mono ?_
  rintro j ⟨⟨W,hW,hP,_⟩,hl,hr⟩
  exact ⟨W,hW,hP,hl W hW (fun i hi => hP i (low _ _ hi)),
    hr W hW (fun i hi => hP i (low _ _ hi))⟩

assert_kernel_only Base.separated
end Zakharov.Family
