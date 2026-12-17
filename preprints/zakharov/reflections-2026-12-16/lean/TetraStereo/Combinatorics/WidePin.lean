import TetraStereo.Combinatorics.WideException
import TetraStereo.Combinatorics.GeoPlaneNine

/-! # The constants and the exact six populations in the rank-two case -/
namespace Zakharov.Family
open Finset Plane
open scoped Classical
variable {n : ℕ} {f : Family 5 n}

def Pattern (a b c u v w : ℕ) :=
  a = 7 ∧ b = 5 ∧ c = 5 ∧ u = 8 ∧ v = 9 ∧ w = 9

def ExceptionalTriangle (x y : Row (Fin n)) :=
  let a := pop x y 0 0
  let b := pop x y 0 2
  let c := pop x y 2 0
  let u := pop x y 1 1
  let v := pop x y 1 0
  let w := pop x y 0 1
  Pattern a b c u v w ∨ Pattern b a c v u w ∨ Pattern c a b w u v

private theorem pin_counts {a b c u v w h : ℕ}
    (hu : u ≤ 8) (hv : v ≤ 9) (hw : w ≤ 9)
    (m : b+c+u = 18) (e : a+b+c+u+v+w = 43)
    (h1 : a+c+v ≤ h) (h2 : a+b+w ≤ h) (hh : 2*h ≤ 42) :
    h = 21 ∧ Pattern a b c u v w := by
  unfold Pattern
  omega

theorem Base.pin (B : Base f 2) (hn : L 5 < n) (cap : L 3 ≤ 9)
    {x y : Row (Fin n)} (fr : Frame (B.b 0) (B.b 1) x y) (h : Triangle x y)
    (hm : Midpoints x y) :
    n = 43 ∧ L 3 = 9 ∧ L 4 = 21 ∧ L 5 = 42 ∧ ExceptionalTriangle x y := by
  have le (a b) := (B.site_cap fr stable_three a b).trans cap
  have hA := B.side_cap fr stable_four (fun i => x i+y i=2) x 1 0 (-1) 2
    (by intro i _; ring) (by intro i hi; omega)
  have hB := B.side_cap fr stable_four (fun i => x i=0) y 0 0 1 0
    (by intro i hi; omega) (by intro i _; ring)
  have hC := B.side_cap fr stable_four (fun i => y i=0) x 1 0 0 0
    (by intro i _; ring) (by intro i hi; omega)
  have ma : pop x y 0 2 + pop x y 2 0 + pop x y 1 1 =
      (univ.filter fun i => x i+y i=2).card :=
    side_total (fun i => by have := h.1 i; omega) (by decide)
  have mb : pop x y 0 0 + pop x y 0 2 + pop x y 0 1 =
      (univ.filter fun i => x i=0).card :=
    side_total (fun i => by have := h.1 i; omega) (by decide)
  have mc : pop x y 0 0 + pop x y 2 0 + pop x y 1 0 =
      (univ.filter fun i => y i=0).card :=
    side_total (fun i => by have := h.1 i; omega) (by decide)
  rw [← ma] at hA
  rw [← mb] at hB
  rw [← mc] at hC
  have ht := h.total
  have finish (I : Support (Fin n)) (z : Row (Fin n)) (s : Thin B I z) :
      n = 43 ∧ L 5 = 42 ∧ 2 * L 4 ≤ 42 ∧ mass I = 18 := by
    obtain ⟨h43,_,_,_,h18,_⟩ := s.exact cap
    have := edel
    have h4 : 2 * L 4 ≤ L 5 := dimension_step 4
    exact ⟨h43,by omega,by omega,h18⟩
  have h3 := le_antisymm cap nine_le
  rcases B.thin_at hn fr h hm with s|s|s
  · obtain ⟨h43,h42,lim,m⟩ := finish _ _ s
    rw [mass_filter,← mc] at m
    have hu : pop x y 1 0 ≤ 8 := by
      have e := s.middle
      unfold level at e
      rw [mass_filter] at e
      simpa only [pop,and_comm] using e
    obtain ⟨h4,hp⟩ := pin_counts hu (le 1 1) (le 0 1) m (by omega) hA (by omega) lim
    exact ⟨h43,h3,h4,h42,Or.inr (Or.inl hp)⟩
  · obtain ⟨h43,h42,lim,m⟩ := finish _ _ s
    rw [mass_filter,← mb] at m
    have hu : pop x y 0 1 ≤ 8 := by
      have e := s.middle
      unfold level at e
      rw [mass_filter] at e
      exact e
    obtain ⟨h4,hp⟩ := pin_counts (h:=L (3+1)) (a:=pop x y 2 0) hu (le 1 1) (le 1 0) m (by omega) (by omega) (by omega) lim
    exact ⟨h43,h3,h4,h42,Or.inr (Or.inr hp)⟩
  · obtain ⟨h43,h42,lim,m⟩ := finish _ _ s
    rw [mass_filter,← ma] at m
    have hu : pop x y 1 1 ≤ 8 := by
      have e := s.middle
      unfold level at e
      rw [mass_filter] at e
      apply le_trans _ e
      apply card_le_card
      intro i hi
      obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    obtain ⟨h4,hp⟩ := pin_counts hu (le 1 0) (le 0 1) m (by omega) hC hB lim
    exact ⟨h43,h3,h4,h42,Or.inl hp⟩

assert_kernel_only Base.pin
end Zakharov.Family
