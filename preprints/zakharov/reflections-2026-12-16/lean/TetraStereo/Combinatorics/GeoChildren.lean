import TetraStereo.Combinatorics.WideException

/-!
# Each nine-label child contributes a second independent direction

A binary splitter on a three-level interval cannot be affine unless
it is constant. On either child, every level has capacity four. All
three levels occur, forcing an additional row.
-/
namespace Zakharov.Family
open Finset Specialize
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 2} {P : Support (Fin n)} {x z : Row (Fin n)}

theorem Thin.separate (s : Thin B P x) (hz : ∀ i, P i → z i = 0 ∨ z i = 1)
    (h : ∃ i j, P i ∧ P j ∧ z i ≠ z j) : ¬Span (layers B.b) P z := by
  rintro ⟨D,hD,a,ha⟩
  choose c w hcw using s.linear
  let v := ∑ l, a (some l) * c l
  let C := a none + ∑ l, a (some l) * w l
  have eq (i) (hi : P i) : D*z i = v*x i+C := by
    rw [ha i hi]
    simp only [Fintype.sum_option,layers,extra,hcw _ _ hi,v,C,mul_one,
      mul_add,sum_add_distrib,sum_mul,mul_assoc]
    ring
  obtain ⟨l,m,u,hl,hm,hu,el,em,eu⟩ := s.levels
  have E := eq l hl
  have M := eq m hm
  have U := eq u hu
  rw [el,mul_zero,zero_add] at E
  rw [em,mul_one] at M
  rw [eu] at U
  have h0 : v = 0 := by
    rcases hz l hl with h|h <;> rw [h] at E <;>
      rcases hz m hm with h|h <;> rw [h] at M <;>
      rcases hz u hu with h|h <;> rw [h] at U <;>
      simp only [mul_zero,mul_one] at E M U <;> omega
  obtain ⟨i,j,hi,hj,ne⟩ := h
  apply ne
  apply mul_left_cancel₀ hD
  rw [eq i hi,eq j hj,h0,zero_mul,zero_mul]

def Child (P : Support (Fin n)) (z : Row (Fin n)) (t : ℤ) := fun i => P i ∧ z i = t

theorem Thin.child (s : Thin B P x) (hz : f.data P z) (ng : ¬Span (layers B.b) P z)
    {t : ℤ} (hm : level P z t = 9) :
    ∃ r, f.data (Child P z t) r ∧ ¬Span (extra (layers B.b) z) (Child P z t) r := by
  let I := Child P z t
  let S := univ.filter I
  have card : #S = 9 := by rw [← mass_filter]; exact hm
  have limit (y : ℤ) : #(S.filter fun i => x i = y) ≤ 4 := by
    choose c w hc using s.linear
    rw [← L_two]
    apply recurs_le stable_two
    refine B.local_fiber hz ng _ ?_ (fun l => c l*y+w l) t ?_ ?_
    · exact fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2.1
    · intro i hi l
      obtain ⟨hS,hy⟩ := mem_filter.mp hi
      exact (hc l _ (mem_filter.mp hS).2.1).trans (by rw [hy])
    · exact fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2.2
  have all (u : ℤ) (hu : 0 ≤ u) (hu' : u ≤ 2) : ∃ i, I i ∧ x i = u := by
    by_contra! h
    let a := if u = 0 then (1:ℤ) else 0
    let b := if u = 2 then (1:ℤ) else 2
    have sub : S ⊆ (S.filter fun i => x i = a) ∪ (S.filter fun i => x i = b) := by
      intro i hi
      have ii := (mem_filter.mp hi).2
      have := s.range _ ii.1
      have := h i ii
      have e : x i = a ∨ x i = b := by unfold a b; split_ifs <;> omega
      simpa only [mem_union,mem_filter,hi,true_and] using e
    have hh := (card_le_card sub).trans (card_union_le _ _)
    have := limit a
    have := limit b
    omega
  obtain ⟨i,hi,ei⟩ := all 0 (by decide) (by decide)
  obtain ⟨j,hj,ej⟩ := all 1 (by decide) (by decide)
  obtain ⟨k,hk,ek⟩ := all 2 (by decide) (by decide)
  have lin (l) : ∃ a c : ℤ, ∀ i, I i → B.b l i = a*x i+c := by
    obtain ⟨a,c,h⟩ := s.linear l
    exact ⟨a,c,fun i hi => h _ hi.1⟩
  obtain ⟨r,hr,hg⟩ := f.gain_line B.b I x lin ⟨i,j,k,hi,hj,hk,by omega,by omega⟩
  refine ⟨r,hr,?_⟩
  rintro ⟨d,hd,a,ha⟩
  refine hg ⟨d,a none*t+a (some none),hd,fun l => a (some (some l)),?_⟩
  intro i hi
  rw [ha i hi]
  simp only [Fintype.sum_option,layers,extra,mul_one,hi.2]
  ring

assert_kernel_only Thin.separate
assert_kernel_only Thin.child
end Zakharov.Family
