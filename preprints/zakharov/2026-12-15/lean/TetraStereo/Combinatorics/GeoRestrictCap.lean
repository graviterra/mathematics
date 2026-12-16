import TetraStereo.Combinatorics.GeoRestrict
import TetraStereo.Combinatorics.WideFailure

/-!
# Population bounds on the restricted edge

A line in a two-dimensional projection is annihilated by a nonconstant
global affine row. A nonconstant local row on the line gives a second
independent direction. Fixing both leaves at most three ambient dimensions.
-/
namespace Zakharov.Family
open Finset Filter Specialize
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 2}
  {I : Support (Fin n)} {x : Row (Fin n)}

theorem Thin.normal (s : Thin B I x) :
    ∃ v : Row (Fin n), f.Global v ∧ f.Free (fun _ : Fin 1 => v) ∧
      ∃ c : ℤ, ∀ i, I i → v i = c := by
  choose a c ha using s.linear
  have nz : ∃ l i, B.b l i ≠ a l*x i+c l := by
    by_contra! h
    have hle : 2 ≤ 1 := B.free.of_span_bound (fun _ : Fin 1 => x) (by
      intro l
      refine ⟨1,one_ne_zero,fun j => j.elim (c l) (fun _ => a l),fun i _ => ?_⟩
      simp [layers,extra,Fintype.sum_option,h l i,add_comm])
    omega
  obtain ⟨l,k,hk⟩ := nz
  let v := fun i => 1 * B.b l i + (-a l) * x i
  have hv : ∀ i, I i → v i = c l := by
    intro i hi
    unfold v
    rw [ha l i hi]
    ring
  obtain ⟨i,_,_,hi,_⟩ := s.levels
  have ne : v k ≠ v i := by
    rw [hv i hi]
    unfold v
    intro h
    apply hk
    linear_combination h
  refine ⟨v,Family.linear (B.mem l) s.mem 1 (-a l),?_,c l,hv⟩
  refine f.free_of_integral _ fun d b h => ?_
  simp only [Fin.sum_univ_one] at h
  have h0 : b 0 = 0 := by
    apply (mul_eq_zero.mp (show b 0 * (v k - v i) = 0 from ?_)).resolve_right (sub_ne_zero.mpr ne)
    linear_combination h k - h i
  exact ⟨by simpa [h0] using h i,fun t => by fin_cases t; exact h0⟩

theorem Thin.cap (s : Thin B I x) {r : Row (Fin n)} (hr : f.data I r)
    (ne : ∃ i j, I i ∧ I j ∧ r i ≠ r j) (t : ℤ) : level I r t ≤ L 3 := by
  obtain ⟨v,hv,free,c,hc⟩ := s.normal
  obtain ⟨i,j,hi,hj,hij⟩ := ne
  have ng : ¬ Span (layers (fun _ : Fin 1 => v)) I r := by
    rintro ⟨D,hD,a,ha⟩
    have h₁ := ha i hi
    have h₂ := ha j hj
    simp only [Fintype.sum_option,layers,extra,Fin.sum_univ_one,hc i hi,hc j hj] at h₁ h₂
    exact hij (mul_left_cancel₀ hD (h₁.trans h₂.symm))
  unfold level
  rw [mass_filter]
  exact recurs_le stable_three (family_fiber (e:=3) (fun _ : Fin 1 => v)
    (fun _ => hv) free hr ng _ (fun _ h => (mem_filter.mp h).2.1) (fun _ => c) t
    (fun i h _ => hc i (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2))

theorem Thin.split (s : Thin B I x) {r : Row (Fin n)} (hr : f.data I r)
    {i j : Fin n} (hi : I i) (hj : I j) (ne : r i ≠ r j)
    (h : ∀ k, I k → r k = r i ∨ r k = r j) : mass I ≤ 2*L 3 := by
  have cap := s.cap hr ⟨i,j,hi,hj,ne⟩
  rw [two_mul]
  refine le_trans ?_ (Nat.add_le_add (cap (r i)) (cap (r j)))
  unfold level
  simp only [mass_filter]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro t ht
  obtain ⟨hm,hI⟩ := mem_filter.mp ht
  exact mem_union.mpr ((h t hI).imp (fun h' => mem_filter.mpr ⟨hm,hI,h'⟩)
    (fun h' => mem_filter.mpr ⟨hm,hI,h'⟩))

assert_kernel_only Thin.normal
assert_kernel_only Thin.cap
assert_kernel_only Thin.split
end Zakharov.Family
