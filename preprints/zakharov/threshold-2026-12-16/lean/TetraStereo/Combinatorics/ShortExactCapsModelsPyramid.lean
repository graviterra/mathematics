import TetraStereo.Combinatorics.ShortExactCapsModelsSlant
import TetraStereo.Combinatorics.ShortExactFour

/-!
# A failed descent on the pyramid forces 21 labels at rank three

A positive-dimensional intrinsic group lies on the base or inside
one of three intrinsic sets on the sloping faces. Thus four distinct
forced maximal groups force one in the base. That constraint holds
for the short rows of the entire base, giving the rank-three case.
-/
namespace Zakharov.Transport
open Short Last Finset Ten Cover EmptySimplexPacking
open scoped Classical

variable {m p q : ℕ} {P : Configuration (Fin m) 3} {S : Finset (Fin m)}

namespace Plane

theorem mean_min {w : S → ℝ} (pos : ∀ i, 0 < w i)
    (avg : ∀ r : S → ℤ, affine (fun i j => (P i.val j : ℚ)) r →
      ∃ k : ℤ, ∑ i, w i * (r i : ℝ) = (k : ℝ))
    (r : S → ℤ) (ha : affine (fun i j => (P i.val j : ℚ)) r)
    (hn : ∀ i, 0 ≤ r i) (nz : ¬ ∀ i, r i = 0) :
    1 ≤ ∑ i, w i * (r i : ℝ) := by
  push Not at nz
  obtain ⟨i,hi⟩ := nz
  obtain ⟨k,hk⟩ := avg r ha
  have h : 0 < ∑ i, w i * (r i : ℝ) :=
    sum_pos' (fun j _ => mul_nonneg (pos j).le (by exact_mod_cast hn j))
      ⟨i,mem_univ _,mul_pos (pos i) (Int.cast_pos.mpr (lt_of_le_of_ne (hn i) hi.symm))⟩
  rw [hk] at h ⊢
  exact_mod_cast (show (1:ℤ) ≤ k from Int.add_one_le_of_lt (Int.cast_pos.mp h))

theorem Intrinsic.pyramid (hs : Intrinsic P S) (mem : ∀ i, P i ∈ model9) :
    (∀ i ∈ S, P i 2 = 0) ∨ ∃ k, ∀ i ∈ S, slant P k i := by
  obtain ⟨w,pos,one,avg⟩ := hs
  have cert : model9.all (fun a => decide (0 ≤ a 2 ∧ ∀ k, 0 ≤ across k a)) := by
    decide +kernel
  have nn (i) := of_decide_eq_true (List.all_eq_true.mp cert _ (mem i))
  by_cases base : ∀ i ∈ S, P i 2 = 0
  · exact .inl base
  right
  by_contra no
  have z := mean_min pos avg (fun i : S => P i.val 2)
    ⟨0,![0,0,1],by simp [Fin.sum_univ_succ]⟩
    (fun i => (nn i.val).1) (fun e => base (fun i h => e ⟨i,h⟩))
  have side (k) : 1 ≤ ∑ i : S, w i * (across k (P i.val) : ℝ) := by
    refine mean_min pos avg _ ?_ (fun i => (nn i.val).2 k)
      (fun e => no ⟨k,fun i h => e ⟨i,h⟩⟩)
    fin_cases k
    · exact ⟨0,![1,0,0],by simp [Fin.sum_univ_succ,across]⟩
    · exact ⟨0,![0,1,0],by simp [Fin.sum_univ_succ,across]⟩
    · exact ⟨4,![-1,-1,-2],fun i => by simp [Fin.sum_univ_succ,across]; ring⟩
  have total (i : S) :
      w i * (across 0 (P i.val) : ℝ) + w i * (across 1 (P i.val) : ℝ) +
      w i * (across 2 (P i.val) : ℝ) + 2 * (w i * (P i.val 2 : ℝ)) = 4 * w i := by
    simp [across]
    ring
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => total i)
  simp only [sum_add_distrib,← mul_sum,one] at eq
  linarith only [eq,z,side 0,side 1,side 2]

private theorem slant_middle (hs : Intrinsic P S) (mem : ∀ i, P i ∈ model9)
    (spread : ∃ i ∈ S, ∃ j ∈ S, P i ≠ P j)
    (k : Fin 3) (hslope : ∀ i ∈ S, slant P k i) : S ⊆ slantPart P k := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,hslope i hi,?_⟩
  by_cases base : ∃ j, slant P k j ∧ P j 2 = 0
  · exact .inr base
  left
  have cert : model9.all (fun a => decide
      (a 2 = 0 ∨ a 2 = 1 ∨ (a 2 = 2 ∧ a = site10 2))) := by decide +kernel
  have range (j : S) : P j.val 2 = 1 ∨ P j.val 2 = 2 ∧ P j.val = site10 2 :=
    (of_decide_eq_true (List.all_eq_true.mp cert _ (mem j.val))).resolve_left
      (fun e => base ⟨j.val,hslope _ j.property,e⟩)
  obtain ⟨w,pos,one,avg⟩ := hs
  by_contra bad
  have h1 := mean_min pos avg (fun j : S => P j.val 2 - 1)
    ⟨-1,![0,0,1],fun j => by simp [Fin.sum_univ_succ]; ring⟩
    (fun j => by change 0 ≤ P j.val 2 - 1; rcases range j with h|⟨h,_⟩ <;> rw [h] <;> decide)
    (fun e => bad (sub_eq_zero.mp (e ⟨i,hi⟩)))
  have h2 := mean_min pos avg (fun j : S => 2 - P j.val 2)
    ⟨2,![0,0,-1],fun j => by simp [Fin.sum_univ_succ]; ring⟩
    (fun j => by change 0 ≤ 2 - P j.val 2; rcases range j with h|⟨h,_⟩ <;> rw [h] <;> decide) (by
      intro h
      have all (j : S) : P j.val = site10 2 :=
        ((range j).resolve_left (by have e : 2 = P j.val 2 := sub_eq_zero.mp (h j); omega)).2
      obtain ⟨a,ha,b,hb,ne⟩ := spread
      exact ne ((all ⟨a,ha⟩).trans (all ⟨b,hb⟩).symm))
  simp only [Int.cast_sub,Int.cast_ofNat,Int.cast_one,mul_sub,sum_sub_distrib,mul_one,
    ← sum_mul,one] at h1 h2
  linarith only [h1,h2]

theorem pyramid_groups (mem : ∀ i, P i ∈ model9) (top : pop P (site10 2) = 4)
    (occ : Occupied (fun j => pop P (site10 j))) (hs : S ∈ positiveGroups P) :
    (∀ i ∈ S, P i 2 = 0) ∨ S ∈ univ.image (slantPart P) := by
  obtain ⟨group,spread⟩ := (positiveGroups_mem _ _).mp hs
  rcases group.2.1.pyramid mem with base|⟨k,hk⟩
  · exact .inl base
  · exact .inr (mem_image.mpr ⟨k,mem_univ _,group.2.2 _ (slant_intrinsic top occ k)
      (slant_middle group.2.1 mem spread k hk)⟩)

end Plane

variable {K : Type} [Field K] [Finite K]
    [Fact p.Prime] [Algebra (ZMod p) K] [Fact q.Prime]
    {X : Fin m → Fin 2 → K} {Y : Fin m → Fin 2 → ZMod q}

theorem model_nine_root (hp : 2^1048576 < p) (hq : 2^1048576 < q)
    (lo : 42 < m) (large : 2 * L 4 < m) (hi : m ≤ 126) (gap : weak p 5 < m)
    (hx : Readout p (Plane.point (reduce p P) X)) (hy : Hollow q (Plane.point (reduce q P) Y))
    (tr : RowsTransfer (Plane.point (reduce p P) X) (Plane.point (reduce q P) Y))
    (hg : Flats (fun j i => P i j)) (mem : ∀ i, P i ∈ model9) :
    ∃ Z : Fin 21 → Fin 4 → ZMod q, ∃ A : Matrix (Fin (3+1)) (Fin 21) ℤ,
      Hollow q Z ∧ Root Z A := by
  obtain ⟨_,_,bot,_,top,occ⟩ := model_nine hq lo large hg hy mem
  have cert : model9.all (fun a => decide (∀ j, (a j).natAbs ≤ 4)) := by decide +kernel
  have small (i j) : (P i j).natAbs ≤ 2^2685 :=
    ((of_decide_eq_true (List.all_eq_true.mp cert _ (mem i))) j).trans (by decide +kernel)
  obtain ⟨A,sub,card,forced⟩ := Plane.four_groups hp hi P small hx gap
  let F := univ.filter fun i => P i 2 = 0
  have base : ∃ T ∈ A, T ⊆ F := by
    by_contra! none
    have le : A ⊆ univ.image (Plane.slantPart P) := by
      intro T ht
      refine (Plane.pyramid_groups mem top occ (sub ht)).resolve_left (fun h => none T ht ?_)
      exact fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩
    have size : A.card ≤ 3 := (card_le_card le).trans (card_image_le.trans (by simp))
    exact (by decide : ¬ 4 ≤ (3:ℕ)) (card ▸ size)
  obtain ⟨T,ht,below⟩ := base
  obtain ⟨v,nv,hu⟩ := forced T ht
  have face : Plane.InPlane P F := by
    refine ⟨fun i => ![P i 0,P i 1],fun j =>
      ⟨0,![if j = 0 then 1 else 0,if j = 1 then 1 else 0],fun i hi => ?_⟩⟩
    fin_cases j <;> simp [Fin.sum_univ_two,(mem_filter.mp hi).2]
  change F.card = 21 at bot
  rw [← bot]
  exact hu.plane_root nv below hp hq hi face hx hy tr (by rw [bot]; decide)

theorem model_nine_false (hp : 2^1048576 < p) (hq : 2^1048576 < q)
    (lo : 42 < m) (large : 2 * L 4 < m) (hi : m ≤ 126) (gap : weak p 5 < m)
    (hx : Readout p (Plane.point (reduce p P) X)) (hy : Hollow q (Plane.point (reduce q P) Y))
    (tr : RowsTransfer (Plane.point (reduce p P) X) (Plane.point (reduce q P) Y))
    (hg : Flats (fun j i => P i j)) (mem : ∀ i, P i ∈ model9)
    : False := by
  obtain ⟨Z,A,hz,hr⟩ := model_nine_root hp hq lo large hi gap hx hy tr hg mem
  exact (by decide : ¬ 21 ≤ (20:ℕ)) (Four.twenty hq hz hr)

assert_kernel_only Plane.Intrinsic.pyramid
assert_kernel_only Plane.pyramid_groups
assert_kernel_only model_nine_root
assert_kernel_only model_nine_false
#print axioms Zakharov.Transport.model_nine_root
#print axioms Zakharov.Transport.model_nine_false
end Zakharov.Transport
