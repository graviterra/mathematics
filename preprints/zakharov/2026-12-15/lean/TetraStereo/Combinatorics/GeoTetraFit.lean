import TetraStereo.Combinatorics.GeoCovers
import TetraStereo.Combinatorics.WideTetra
import TetraStereo.Combinatorics.GeoRestrict

/-!
# From a rational fit in the third dilate of the simplex to a tetrahedral chart

A square rational affine parametrization of independent rows is invertible.
Specialize to large primes, invert the linear part on a finite space and
lift back to rational span. The remaining coordinate is three minus the sum.
-/
namespace Zakharov.Family
open Finset Filter Specialize
open scoped Classical
variable {d k n : ℕ}

theorem Free.reverse_span {f : Family d n} {b : Fin k → Row (Fin n)}
    (hi : f.Free b) {z : Fin k → Row (Fin n)}
    (h : ∀ l, Span (layers z) (fun _ => True) (b l)) {r : Row (Fin n)}
    (hr : Span (layers z) (fun _ => True) r) :
    Span (layers b) (fun _ => True) r := by
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => hj.trans_le (f.grows j)
  have he := eventually_all.mpr fun l => (span_iff _ _ _ u f.p f.prime big).mp (h l)
  apply (span_iff _ _ _ u f.p f.prime big).mpr
  have ht := (span_iff _ _ _ u f.p f.prime big).mp hr
  refine ((he.and hi).and ht).mono ?_
  rintro j ⟨⟨hj,hf⟩,v,hv⟩
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  letI : NeZero (f.p j) := ⟨(f.prime j).ne_zero⟩
  choose w hw using hj
  have hh (l i) : (b l i : ZMod (f.p j)) = w l none +
      ∑ t, w l (some t) * (z t i : ZMod (f.p j)) := by
    simpa [layers,extra,Fintype.sum_option] using hw l i trivial
  let T := fun (a : Fin k → ZMod (f.p j)) (l : Fin k) => ∑ r, a r * w r (some l)
  have decomp (a : Fin k → ZMod (f.p j)) (i : Fin n) :
      ∑ r, a r * (b r i : ZMod (f.p j)) =
      (∑ r, a r * w r none) + ∑ l, T a l * (z l i : ZMod (f.p j)) := by
    simp only [hh,T,mul_add,mul_sum,sum_mul,mul_assoc,sum_add_distrib]
    rw [sum_comm (s := univ) (t := univ)
      (f := fun r l => a r * (w r (some l) * (z l i : ZMod (f.p j))))]
  have inj : Function.Injective T := by
    intro a a' eq
    have hv (l : Fin k) : T (fun r => a r - a' r) l = 0 := by
      simp only [T,sub_mul,sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun eq l)
    have hm := hf (-(∑ r, (a r - a' r) * w r none)) (fun r => a r - a' r)
      (fun i => by rw [decomp]; simp [hv])
    exact funext fun r => sub_eq_zero.mp (hm.2 r)
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj (fun l => v (some l))
  refine ⟨fun t => t.elim (v none - ∑ r, a r * w r none) a,fun i _ => ?_⟩
  rw [hv i trivial]
  simp only [layers,extra,Fintype.sum_option,Option.elim,Int.cast_one,mul_one,decomp,ha]
  ring

private theorem gen_span {z : Fin k → Row (Fin n)} {r : Row (Fin n)}
    (h : Generated (fun i j => z j i) (fun _ => True) r) :
    Span (layers z) (fun _ => True) r := by
  obtain ⟨m,c,hm,a,ha⟩ := h
  refine ⟨m,hm,fun t => t.elim c a,fun i hi => ?_⟩
  simpa [layers,extra,Fintype.sum_option] using ha i hi

theorem Free.reverse_generated {f : Family d n} {b : Fin k → Row (Fin n)}
    (hi : f.Free b) {Y : Configuration (Fin n) k}
    (h : ∀ l, Generated Y (fun _ => True) (b l)) {r : Row (Fin n)}
    (hr : Generated Y (fun _ => True) r) :
    Generated (fun i j => b j i) (fun _ => True) r := by
  obtain ⟨m,hm,a,ha⟩ := hi.reverse_span (z:=fun j i => Y i j)
    (fun l => gen_span (h l)) (gen_span hr)
  refine ⟨m,a none,hm,fun t => a (some t),fun i hh => ?_⟩
  simpa [layers,extra,Fintype.sum_option] using ha i hh

private def bary (p : Ten.Point) : Fin 4 → ℤ :=
  Fin.cons (3 - ∑ j, p j) p

private theorem bary_ok (p : Ten.Point) (h : p ∈ Ten.model7) :
    ∀ j, 0 ≤ bary p j ∧ bary p j < 4 := by
  have cert : Ten.model7.all
      (fun p => decide (∀ j, 0 ≤ bary p j ∧ bary p j < 4)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert p h)

private theorem bary_gen (Y : Configuration (Fin n) 3) (j : Fin 4) :
    Generated Y (fun _ => True) (fun i => bary (Y i) j) := by
  refine Fin.cases ?_ (fun l => ?_) j
  · exact ⟨1,3,by decide,fun _ => -1,fun i _ => by simp [bary,sub_eq_add_neg]⟩
  · exact ⟨1,0,by decide,fun k => if k = l then 1 else 0,fun i _ => by simp [bary]⟩

theorem Base.tetraFit {f : Family 5 n} (B : Base f 3)
    (fit : Ten.Fits (fun i j => B.b j i) Ten.model7) : Nonempty (Tetra B) := by
  obtain ⟨Y,hm,hg⟩ := fit
  let c : Fin n → Site := fun i j => ⟨(bary (Y i) j).toNat,by
    have h := bary_ok (Y i) (hm i) j
    omega⟩
  have hc (i j) : ((c i j).val : ℤ) = bary (Y i) j :=
    Int.toNat_of_nonneg (bary_ok (Y i) (hm i) j).1
  refine ⟨⟨c,?_,?_,?_⟩⟩
  · intro i
    apply Int.ofNat_injective
    change ((∑ j, (c i j).val : ℕ) : ℤ) = (3 : ℤ)
    simp only [Nat.cast_sum,hc]
    rw [Fin.sum_univ_succ]
    simp [bary]
  · intro j
    simp only [hc]
    exact B.free.reverse_generated (Y:=Y) hg (bary_gen Y j)
  · intro i j eq l
    have e : Y i = Y j := by
      funext t
      have ht := congrArg (fun p : Site => ((p t.succ).val : ℤ)) eq
      simpa only [hc,bary,Fin.cons_succ] using ht
    obtain ⟨m,c₀,hm₀,a,ha⟩ := hg l
    apply mul_left_cancel₀ hm₀
    change m * (fun i => B.b l i) i = m * (fun i => B.b l i) j
    rw [ha i trivial,ha j trivial,e]

assert_kernel_only Free.reverse_span
assert_kernel_only Free.reverse_generated
assert_kernel_only Base.tetraFit
end Zakharov.Family
