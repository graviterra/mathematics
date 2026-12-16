import TetraStereo.Combinatorics.WideFailure

/-! # A five-label corner fixes all three transverse height coefficients -/
namespace Zakharov.Family
open Filter Finset
open scoped Classical
variable {n : ℕ} {f : Family 5 n}

theorem Base.corner (B : Base f 2) (J : Support (Fin n)) (many : 5 ≤ mass J)
    (flat : ∀ i j, J i → J j → ∀ l, B.b l i = B.b l j) :
    ∀ᶠ j in (u : Filter ℕ), ∀ (W : Fin n → ZMod (f.p j)),
    (∃ (c : ZMod (f.p j)) (a : Fin 5 → ZMod (f.p j)),
      ∀ i, W i = c + ∑ k, a k * f.X j i k) →
    (∀ i, J i → W i = 0) → ∃ (c : ZMod (f.p j)) (a : Fin 2 → ZMod (f.p j)),
      ∀ i, W i = c + ∑ k, a k * B.b k i := by
  by_contra hn
  have ht := Ultrafilter.eventually_not.mpr hn
  obtain ⟨⟨o,ho⟩⟩ : Nonempty (Subtype J) :=
    Fintype.card_pos_iff.mp ((by decide : 0 < 5).trans_le many)
  suffices r : Recurs 2 (mass J) by
    have h := recurs_le stable_two r
    rw [L_two] at h
    omega
  intro M
  have big : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => hj.trans_le (f.grows j)
  have ag := eventually_all.mpr fun l => (f.affine _ _).mp (B.mem l)
  obtain ⟨j,hM,hi,ha,bad⟩ := (big.and (B.free.and (ag.and ht))).exists
  push_neg at bad
  obtain ⟨R,⟨c,a,he⟩,zero,hm⟩ := bad
  have fail : ¬ ∃ (c : ZMod (f.p j)) (a : Fin 2 → ZMod (f.p j)),
      ∀ i, R i = c + ∑ k, a k * B.b k i := by
    push_neg; exact hm
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  let b := B.b
  let W : Fin (2+1) → Fin n → ZMod (f.p j) := Fin.cons R (fun l i => (b l i : ZMod (f.p j)))
  have gen (l) : ∃ C : ZMod (f.p j), ∃ A : Fin 5 → ZMod (f.p j),
      ∀ i, W l i = C + ∑ j', A j' * f.X j i j' := by
    refine Fin.cases ⟨c,a,he⟩ ?_ l
    intro u
    obtain ⟨p,q,hq⟩ := ha u
    exact ⟨p,q,fun i => hq i trivial⟩
  have ind (C : ZMod (f.p j)) (A : Fin (2+1) → ZMod (f.p j))
      (ho : ∀ i, C + ∑ l, A l * W l i = 0) : C = 0 ∧ ∀ l, A l = 0 := by
    simp only [Fin.sum_univ_succ (n:=2),W,Fin.cons_zero,Fin.cons_succ] at ho
    have hz : A 0 = 0 := by
      by_contra hh
      apply fail
      refine ⟨-(A 0)⁻¹ * C,fun l => -(A 0)⁻¹ * A l.succ,?_⟩
      intro i
      simp only [mul_assoc,← mul_sum]
      rw [← mul_add]
      have hh' : C + ∑ l, A l.succ * (b l i : ZMod (f.p j)) = -(A 0 * R i) := by
        linear_combination ho i
      rw [hh',neg_mul_neg,inv_mul_cancel_left₀ hh]
    simp only [hz,zero_mul,zero_add] at ho
    obtain ⟨hh,hq⟩ := hi C (fun l => A l.succ) ho
    exact ⟨hh,fun l => Fin.cases hz hq l⟩
  obtain ⟨Y,hY⟩ := many_fields (d:=2+1) (e:=2) (f.X j) W gen ind
  let g := (Fintype.equivFin (Subtype J)).symm
  let i (a : Fin (mass J)) := (g a).val
  let Z : Fin (2+1) → ZMod (f.p j) := Fin.cons 0 (fun l => (b l o : ZMod (f.p j)))
  have fix (l : Fin (2+1)) (u) : W l (i u) = Z l := by
    refine Fin.cases ?_ ?_ l
    · exact zero _ (g u).property
    · intro k
      change (b k (i u) : ZMod (f.p j)) = (b k o : ZMod (f.p j))
      rw [show b k (i u) = b k o from flat _ o (g u).property ho k]
  refine ⟨f.p j,hM.le,f.prime j,fun a l => Y l (i a),?_⟩
  intro p hz s t
  apply g.injective
  apply Subtype.ext
  apply f.hollow j (fun q => i (p q)) _ s t
  have hY' (l : Fin 2) : ∑ q, Y l (i (p q)) = 0 := by
    simpa only [sum_apply,Pi.zero_apply] using congrFun hz l
  funext l
  obtain ⟨d,c',w,hw⟩ := hY (fun i => f.X j i l)
    ⟨0,fun t => if t = l then 1 else 0,fun i => by simp⟩
  simp only [sum_apply,Pi.zero_apply,hw,fix,sum_add_distrib]
  rw [sum_comm]
  simp [← mul_sum,hY',nsmul_eq_mul]

assert_kernel_only Base.corner
end Zakharov.Family
