import TetraStereo.Combinatorics.GeoActualFit

/-!
# Anchoring the medial triangle equations in the third dilate

The four face centers are an affine frame. With their values fixed, the
three sums in each column determine its three edge readings, provided
that two is invertible. No conditions on the diagonal entries are used.
-/
namespace Zakharov.Last
open Family Face Finset
variable {p : ℕ} [Fact p.Prime]

private theorem other_indices : ∀ i j : Fin 4, i ≠ j → ∃ k l, Distinct i j k l := by
  unfold Distinct
  decide +kernel

theorem anchor_zero (hp : 3 < p) (R : Fin 4 → Fin 4 → ZMod p) (S : Fin 4 → ZMod p)
    (h : ∀ i j k l, Distinct i j k l → R i j + R k j = 2 * S l)
    (hs : ∀ l, S l = 0) : ∀ i j, i ≠ j → R i j = 0 := by
  have ne : (2:ZMod p) ≠ 0 := by
    intro bad
    have e : ((2 : ℕ) : ZMod p) = 0 := by simpa using bad
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega))
      ((ZMod.natCast_eq_zero_iff _ _).mp e)
  intro i j hne
  obtain ⟨k,l,hd⟩ := other_indices i j hne
  have e := h i j k l hd
  have f := h i j l k (by unfold Distinct at *; grind)
  have g := h k j l i (by unfold Distinct at *; grind)
  simp only [hs,mul_zero] at e f g
  apply (mul_eq_zero.mp (show (2:ZMod p) * R i j = 0 from ?_)).resolve_left ne
  linear_combination e + f - g

private theorem midpoint_reading (c : ZMod p) (u : Fin 3 → ZMod p)
    {i j k l : Fin 4} (hd : Distinct i j k l) :
    (c + ∑ t, u t * (Tetra.tail (along i j) t : ZMod p)) +
    (c + ∑ t, u t * (Tetra.tail (along k j) t : ZMod p)) =
    2 * (c + ∑ t, u t * (Tetra.tail (center l) t : ZMod p)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
  obtain ⟨_,_,_,_,mid⟩ := Tetra.line_sites i j k l h1 h2 h3 h4 h5 h6
  rw [add_add_add_comm,← Finset.sum_add_distrib,mul_add,two_mul c,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_add,← Int.cast_add,mid t,Int.cast_mul,Int.cast_ofNat]
  ring

theorem anchor_affine (hp : 3 < p) (R : Fin 4 → Fin 4 → ZMod p) (S : Fin 4 → ZMod p)
    (h : ∀ i j k l, Distinct i j k l → R i j + R k j = 2 * S l) :
    ∃ c : ZMod p, ∃ u : Fin 3 → ZMod p,
      (∀ i j, i ≠ j → R i j = c + ∑ t, u t * (Tetra.tail (along i j) t : ZMod p)) ∧
      ∀ l, S l = c + ∑ t, u t * (Tetra.tail (center l) t : ZMod p) := by
  let c := S 1 + S 2 + S 3 - 2 * S 0
  let u (t : Fin 3) := S 0 - S t.succ
  let g (q : Site) := c + ∑ t, u t * (Tetra.tail q t : ZMod p)
  have eq (l : Fin 4) : S l = g (center l) := by
    fin_cases l <;> simp +decide [g,c,u,Tetra.tail,Family.center,Fin.sum_univ_three] <;> ring
  refine ⟨c,u,?_,eq⟩
  have ee : ∀ i j k l, Distinct i j k l →
      (R i j - g (along i j)) + (R k j - g (along k j)) = 2 * (S l - g (center l)) := by
    intro i j k l hd
    rw [sub_add_sub_comm,h i j k l hd,mul_sub]
    exact congrArg (fun x => 2 * S l - x) (midpoint_reading c u hd)
  exact fun i j hne => sub_eq_zero.mp (anchor_zero hp
    (fun i j => R i j - g (along i j)) (fun l => S l - g (center l))
    ee (fun l => sub_eq_zero.mpr (eq l)) i j hne)

assert_kernel_only anchor_zero
assert_kernel_only anchor_affine
end Zakharov.Last
