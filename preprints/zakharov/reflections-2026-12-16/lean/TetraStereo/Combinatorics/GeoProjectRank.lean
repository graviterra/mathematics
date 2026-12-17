import TetraStereo.Combinatorics.GeoProjectFourCases
import TetraStereo.Combinatorics.GeoRestrictLift
import TetraStereo.Combinatorics.GeoClassFew

/-!
# Rank drop on any proper level

Extend independent local rows individually over the integers after clearing
denominators. They stay independent together with a nonconstant normal
because restricting a dependence to the level kills the normal.
-/
namespace Zakharov.Family
open Finset Specialize
open scoped Classical
variable {d n k m e : ℕ} {f : Family d n} {I : Support (Fin n)}
  {b : Fin k → Row (Fin n)} {v : Row (Fin n)}

def PatchGain (f : Family d n) (b : Fin k → Row (Fin n)) (I : Support (Fin n)) :=
  ∃ r, f.data I r ∧ ¬ Generated (fun i j => b j i) I r

theorem span_global {r : Row (Fin n)} (hr : Generated (fun i j => b j i) (fun _ => True) r) :
    Span (layers b) (fun _ => True) r := by
  obtain ⟨m,c,hm,a,ha⟩ := hr
  refine ⟨m,hm,fun t => t.elim c a,fun i hi => ?_⟩
  simpa [layers,extra,Fintype.sum_option] using ha i hi

theorem rank_cut {g : Family e (mass I)} (D : Base g m)
    (he : g.data = (f.subfamily (inc I)).data)
    (hv : Span (layers b) (fun _ => True) v)
    {c : ℤ} (flat : ∀ i, I i → v i = c) (outside : ∃ i, v i ≠ c)
    (on : ∀ r, f.data I r → Span (layers b) I r) : m+1 ≤ k := by
  have ext (j) : ∃ M : ℤ, M ≠ 0 ∧ ∃ a : Option (Fin k) → ℤ,
      ∀ i, M * D.b j i = ∑ l, a l * layers b l (inc I i) := by
    have hj := D.mem j
    unfold Global at hj
    rw [he] at hj
    obtain ⟨r,hr,eq⟩ := f.patch_extend I hj
    obtain ⟨M,hM,a,ha⟩ := on r hr
    exact ⟨M,hM,a,fun i => by rw [← eq,ha _ (inc_mem I i)]⟩
  choose M hm a ha using ext
  let L (j : Fin m) (i : Fin n) := ∑ l, a j l * layers b l i
  have hl (j i) : L j (inc I i) = M j * D.b j i := (ha j i).symm
  have free : f.Free (Fin.cons v L) := by
    apply f.free_of_integral
    intro t p hp
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at hp
    have z := D.free.full (t + p 0 * c) (fun j => p j.succ * M j) (by
      intro i
      simpa only [hl,flat _ (inc_mem I i),mul_assoc,add_assoc] using hp (inc I i))
    have hz (j : Fin m) : p j.succ = 0 := (mul_eq_zero.mp (z.2 j)).resolve_right (hm j)
    obtain ⟨i,hi⟩ := outside
    have h := hp i
    simp only [hz,zero_mul,sum_const_zero,add_zero] at h
    have h0 : p 0 = 0 :=
      (mul_eq_zero.mp (show p 0 * (v i-c) = 0 from by linear_combination h - z.1)).resolve_right
        (sub_ne_zero.mpr hi)
    exact ⟨by simpa [h0] using h,fun j => Fin.cases h0 hz j⟩
  refine free.of_span_bound b ?_
  intro j
  refine Fin.cases hv (fun t => ?_) j
  exact ⟨1,one_ne_zero,a t,fun i _ => by simp only [Fin.cons_succ,one_mul,L]⟩

theorem rank_cut_gain {g : Family e (mass I)} (D : Base g m)
    (he : g.data = (f.subfamily (inc I)).data)
    (hv : Span (layers b) (fun _ => True) v)
    {c : ℤ} (flat : ∀ i, I i → v i = c) (away : ∃ i, v i ≠ c)
    (big : k ≤ m) : f.PatchGain b I := by
  by_contra h
  have le := rank_cut D he hv flat away (fun r hr => by
    by_contra hn
    apply h
    refine ⟨r,hr,?_⟩
    rintro ⟨M,C,hM,a,ha⟩
    refine hn ⟨M,hM,fun t => t.elim C a,fun i hi => ?_⟩
    simpa [layers,extra,Fintype.sum_option] using ha i hi)
  omega

theorem rank_cut_two {g : Family e (mass I)} (D : Base g m)
    (he : g.data = (f.subfamily (inc I)).data)
    (hv : Span (layers b) (fun _ => True) v)
    {c : ℤ} (flat : ∀ i, I i → v i = c) (away : ∃ i, v i ≠ c)
    (big : k < m) : f.TwoGain b I := by
  obtain ⟨r,hr,ng⟩ := rank_cut_gain D he hv flat away big.le
  let b' : Fin (k+1) → Row (Fin n) := Fin.cons r b
  have hv' : Span (layers b') (fun _ => True) v := by
    obtain ⟨M,hM,a,ha⟩ := hv
    refine ⟨M,hM,fun t => t.elim (a none) (Fin.cons 0 (fun l => a (some l))),fun i hi => ?_⟩
    rw [ha _ hi]
    simp [layers,extra,Fintype.sum_option,b',Fin.sum_univ_succ]
  obtain ⟨s,hs,ns⟩ := rank_cut_gain D he hv' flat away big
  refine ⟨r,s,hr,hs,outside ng,?_⟩
  rintro ⟨M,hM,a,ha⟩
  apply ns
  refine ⟨M,a (some none),hM,Fin.cons (a none) (fun j => a (some (some j))),fun i hi => ?_⟩
  rw [ha i hi]
  simp only [Fintype.sum_option,layers,extra,b',Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    mul_one]
  ac_rfl

theorem Base.span_total (B : Base f k) (h : f.Global v) :
    Span (layers B.b) (fun _ => True) v := by
  obtain ⟨c,a,ha⟩ := B.span v h
  exact span_global ⟨1,c,one_ne_zero,a,fun i _ => by rw [one_mul,ha]⟩

theorem cut_at {f : Family (d+1) n} (hv : f.Global v)
    {c : ℤ} (flat : ∀ i, I i → v i = c) (away : ∃ i, v i ≠ c) (pos : 0 < mass I) :
    ∃ g : Family d (mass I), g.data = (f.subfamily (inc I)).data := by
  have hf : f.Free (fun _ : Fin 1 => v) := by
    apply f.free_of_integral
    intro t p h
    simp only [Fin.sum_univ_one] at h
    obtain ⟨i,hi⟩ := away
    let j : Fin (mass I) := ⟨0,pos⟩
    have e := h (inc I j)
    rw [flat _ (inc_mem I j)] at e
    have h0 : p 0 = 0 :=
      (mul_eq_zero.mp (show p 0 * (v i - c) = 0 from by linear_combination h i - e)).resolve_right
        (sub_ne_zero.mpr hi)
    exact ⟨by simpa [h0] using e,fun l => by fin_cases l; exact h0⟩
  exact f.compress (inc I) hv hf c (fun i => flat _ (inc_mem I i))

assert_kernel_only rank_cut
assert_kernel_only rank_cut_gain
assert_kernel_only rank_cut_two
assert_kernel_only cut_at
end Zakharov.Family
