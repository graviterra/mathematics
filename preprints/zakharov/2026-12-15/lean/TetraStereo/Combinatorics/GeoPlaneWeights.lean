import TetraStereo.Combinatorics.GeoPlaneSites

/-!
# The three side alternatives from the recurring family

Translate affine-plane normalization back to the original label counts.
The only numerical input beyond total size is the point cap L(e) ≤ 9.
-/
namespace Zakharov.Family
open Finset Plane
open scoped Classical
variable {e n : ℕ} {f : Family (2+e) n} {x y : Fin n → ℤ}

theorem Base.site_cap (B : Base f 2) (fr : Frame (B.b 0) (B.b 1) x y)
    (st : Stabilizes e) (a b : ℤ) : pop x y a b ≤ L e := by
  obtain ⟨u,v,w,h⟩ := fr.xform
  obtain ⟨r,s,t,g⟩ := fr.yform
  apply recurs_le st
  apply B.fiber _ ![u*a+v*b+w,r*a+s*b+t]
  intro i hi l
  obtain ⟨hx,hy⟩ := (mem_filter.mp hi).2
  fin_cases l
  · change B.b 0 i = u*a+v*b+w
    rw [h,hx,hy]
  · change B.b 1 i = r*a+s*b+t
    rw [g,hx,hy]

theorem Base.side_cap (B : Base f 2) (fr : Frame (B.b 0) (B.b 1) x y)
    (st : Stabilizes (e+1))
    (I : Fin n → Prop) [DecidablePred I] (z : Fin n → ℤ) (p q r s : ℤ)
    (hx : ∀ i, I i → x i = p*z i+q) (hy : ∀ i, I i → y i = r*z i+s) :
    (univ.filter I).card ≤ L (e+1) := by
  apply recurs_le st
  apply B.flat _ (fun _ => z)
  intro l
  have hf : Form x y (B.b l) := by
    fin_cases l
    · exact fr.xform
    · exact fr.yform
  obtain ⟨a,b,c,h⟩ := hf
  refine ⟨1,a*q+b*s+c,one_ne_zero,fun _ => a*p+b*r,fun i hi => ?_⟩
  have hit := (mem_filter.mp hi).2
  rw [Fin.sum_univ_one,h,hx i hit,hy i hit]
  ring

theorem Base.side_limit (B : Base f 2) (fr : Frame (B.b 0) (B.b 1) x y)
    (st : Stabilizes (e+1)) (hn : L (2+e) < n)
    (I : Fin n → Prop) [DecidablePred I] (z : Fin n → ℤ) (p q r s : ℤ)
    (hx : ∀ i, I i → x i = p*z i+q) (hy : ∀ i, I i → y i = r*z i+s) :
    2*(univ.filter I).card < n := by
  have hs := B.side_cap fr st I z p q r s hx hy
  rw [Nat.add_comm 2 e] at hn
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hs) ((dimension_step (e+1)).trans_lt hn)

theorem Base.triangle_weights (B : Base f 2) (fr : Frame (B.b 0) (B.b 1) x y)
    (h : Triangle x y) (hn : L (2+e) < n) (st : Stabilizes e) (st1 : Stabilizes (e+1))
    (hh : 43 ≤ n) (cap : L e ≤ 9) :
    SideCase (fun i => y i = 0) x ∧ SideCase (fun i => x i = 0) y ∧
    SideCase (fun i => x i + y i = 2) x := by
  have le (a b) := (Base.site_cap B fr st a b).trans cap
  have hA := B.side_limit fr st1 hn (fun i => x i+y i=2) x 1 0 (-1) 2
    (by intro i _; ring) (by intro i hi; omega)
  have hB := B.side_limit fr st1 hn (fun i => x i=0) y 0 0 1 0
    (by intro i hi; omega) (by intro i _; ring)
  have hC := B.side_limit fr st1 hn (fun i => y i=0) x 1 0 0 0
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
  obtain ⟨_,pA,cA⟩ := large_triangle (le 0 0) (le 0 2) (le 2 0)
    (le 1 1) (le 1 0) (le 0 1) hA hC hB (by omega) hh
  obtain ⟨_,pB,cB⟩ := large_triangle (le 2 0) (le 0 0) (le 0 2)
    (le 0 1) (le 1 1) (le 1 0) hB (by omega) (by omega) (by omega) hh
  obtain ⟨_,pC,cC⟩ := large_triangle (le 0 2) (le 0 0) (le 2 0)
    (le 1 0) (le 1 1) (le 0 1) hC hA (by omega) (by omega) hh
  refine ⟨side_case mc ?_ ?_ ?_ pC ?_,side_case mb ?_ ?_ ?_ pB ?_,
    side_case ma ?_ ?_ ?_ pA ?_⟩ <;> first | (intro i; omega) | omega

assert_kernel_only Base.site_cap
assert_kernel_only Base.side_cap
assert_kernel_only Base.triangle_weights
end Zakharov.Family
