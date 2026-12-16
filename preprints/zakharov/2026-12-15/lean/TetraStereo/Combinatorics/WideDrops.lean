import TetraStereo.Combinatorics.WideCompletions

/-!
# A localized population bound

A bounded row independent of the global coordinates on a single patch
can be extended over each prime field. The extension need not be bounded
outside the patch. The bound applies to fibers of this augmented map.
-/
namespace Zakharov.Family
open Filter Finset Specialize
open scoped Classical
variable {k e n : ℕ}

theorem outside {b : Fin k → Row (Fin n)}
    {I : Support (Fin n)} {r : Row (Fin n)}
    (hg : ¬ Generated (fun i l => b l i) I r) :
    ¬ Span (layers b) I r := by
  rintro ⟨c,hc,a,ha⟩
  refine hg ⟨c,a none,hc,fun j => a (some j),fun i hi => ?_⟩
  simpa [Fintype.sum_option,layers,extra] using ha i hi

theorem family_fiber {f : Family (k+1+e) n} (b : Fin k → Row (Fin n))
    (mem : ∀ l, f.Global (b l)) (free : f.Free b)
    {I : Support (Fin n)} {r : Row (Fin n)} (hr : f.data I r)
    (ng : ¬ Span (layers b) I r) (S : Finset (Fin n)) (sub : ∀ i ∈ S, I i)
    (z : Fin k → ℤ) (t : ℤ) (hb : ∀ i ∈ S, ∀ l, b l i = z l)
    (ht : ∀ i ∈ S, r i = t) : Recurs e S.card := by
  intro M
  have big (m : ℕ) : ∀ᶠ j in (u : Filter ℕ), m < f.p j :=
    ((eventually_gt_atTop m).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => hj.trans_le (f.grows j)
  have miss : ∀ᶠ j in (u : Filter ℕ), ¬ ModSpan (f.p j) (layers b) I r :=
    Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u f.p f.prime big).mpr ng)
  have ag := eventually_all.mpr fun l => (f.affine _ _).mp (mem l)
  obtain ⟨j,hM,hm,hi,ha,c,a,he⟩ :=
    ((big M).and (miss.and (free.and (ag.and ((f.affine _ _).mp hr))))).exists
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  let R i := c + ∑ l, a l * f.X j i l
  let W : Fin (k+1) → Fin n → ZMod (f.p j) := Fin.cons R (fun l i => (b l i : ZMod (f.p j)))
  have gen (l) : ∃ C : ZMod (f.p j), ∃ A : Fin (k+1+e) → ZMod (f.p j),
      ∀ i, W l i = C + ∑ j', A j' * f.X j i j' := by
    refine Fin.cases ⟨c,a,fun _ => rfl⟩ ?_ l
    intro u
    obtain ⟨p,q,hq⟩ := ha u
    exact ⟨p,q,fun i => hq i trivial⟩
  have ind (C : ZMod (f.p j)) (A : Fin (k+1) → ZMod (f.p j))
      (ho : ∀ i, C + ∑ l, A l * W l i = 0) : C = 0 ∧ ∀ l, A l = 0 := by
    simp only [Fin.sum_univ_succ,W,Fin.cons_zero,Fin.cons_succ] at ho
    have hz : A 0 = 0 := by
      by_contra hh
      apply hm
      refine ⟨fun l => l.elim (-(A 0)⁻¹ * C) (fun l => -(A 0)⁻¹ * A l.succ),?_⟩
      intro i hI
      rw [he i hI]
      change R i = _
      simp only [Fintype.sum_option,Option.elim,layers,extra,Int.cast_one,mul_one,mul_assoc,← mul_sum]
      rw [← mul_add]
      have hh' : C + ∑ l, A l.succ * (b l i : ZMod (f.p j)) = -(A 0 * R i) := by
        linear_combination ho i
      rw [hh',neg_mul_neg,inv_mul_cancel_left₀ hh]
    simp only [hz,zero_mul,zero_add] at ho
    obtain ⟨hh,hq⟩ := hi C (fun l => A l.succ) ho
    exact ⟨hh,fun l => Fin.cases hz hq l⟩
  obtain ⟨Y,hY⟩ := many_fields (d:=k+1) (e:=e) (f.X j) W gen ind
  let g : Fin S.card ≃ ↥S := S.equivFin.symm
  let i (a : Fin S.card) := (g a).val
  let Z : Fin (k+1) → ZMod (f.p j) := Fin.cons (t : ZMod (f.p j)) (fun l => (z l : ZMod (f.p j)))
  have fix (l : Fin (k+1)) (u) : W l (i u) = Z l := by
    refine Fin.cases ?_ ?_ l
    · change R (i u) = (t : ZMod (f.p j))
      rw [← ht _ (g u).property, he _ (sub _ (g u).property)]
    · intro k
      simp [W,Z,i,hb _ (g u).property]
  refine ⟨f.p j,hM.le,f.prime j,fun a l => Y l (i a),?_⟩
  intro p hz s t
  apply g.injective
  apply Subtype.ext
  apply f.hollow j (fun q => i (p q)) _ s t
  have hY' (l : Fin e) : ∑ q, Y l (i (p q)) = 0 := by
    simpa only [sum_apply,Pi.zero_apply] using congrFun hz l
  funext l
  obtain ⟨d,c',w,hw⟩ := hY (fun i => f.X j i l)
    ⟨0,fun t => if t = l then 1 else 0,fun i => by simp⟩
  simp only [sum_apply,Pi.zero_apply,hw,fix,sum_add_distrib]
  rw [sum_comm]
  simp [← mul_sum,hY',nsmul_eq_mul]

theorem Base.local_fiber {f : Family (k+1+e) n} (B : Base f k)
    {I : Support (Fin n)} {r : Row (Fin n)} (hr : f.data I r)
    (ng : ¬ Span (layers B.b) I r) (S : Finset (Fin n)) (sub : ∀ i ∈ S, I i)
    (z : Fin k → ℤ) (t : ℤ) (hb : ∀ i ∈ S, ∀ l, B.b l i = z l)
    (ht : ∀ i ∈ S, r i = t) : Recurs e S.card :=
  family_fiber B.b B.mem B.free hr ng S sub z t hb ht

assert_kernel_only family_fiber
assert_kernel_only Base.local_fiber
end Zakharov.Family
