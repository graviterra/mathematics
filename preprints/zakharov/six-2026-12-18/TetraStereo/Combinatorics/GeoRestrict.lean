import TetraStereo.Combinatorics.WideSecond

/-!
# Exact local rank on an edge with only one extra direction

Reindexing a patch does not change its eventual row space. A failed second
gain puts that space in the rational affine span of the edge parameter and
the first gain. A third level rules out dimension one.
-/
namespace Zakharov.Family
open Finset Filter Specialize
open scoped Classical
variable {d n k : ℕ}

noncomputable def inc (I : Support (Fin n)) :
    Fin (Fintype.card (Subtype I)) ↪ Fin n :=
  (Fintype.equivFin (Subtype I)).symm.toEmbedding.trans (Function.Embedding.subtype I)

theorem inc_mem (I : Support (Fin n)) (i) : I (inc I i) :=
  ((Fintype.equivFin (Subtype I)).symm i).property

@[simp] theorem inc_equiv (I : Support (Fin n)) (i : Fin n) (hi : I i) :
    inc I (Fintype.equivFin (Subtype I) ⟨i,hi⟩) = i := by simp [inc]

theorem patch_global (f : Family d n) (I : Support (Fin n)) (r : Row (Fin n)) :
    (f.subfamily (inc I)).Global (fun j => r (inc I j)) ↔ f.data I r := by
  rw [Global,affine,affine]
  constructor
  · intro h
    refine h.mono ?_
    rintro j ⟨c,a,ha⟩
    exact ⟨c,a, fun i hi => by
      simpa [subfamily] using ha (Fintype.equivFin (Subtype I) ⟨i,hi⟩) trivial⟩
  · intro h
    refine h.mono ?_
    rintro j ⟨c,a,ha⟩
    exact ⟨c,a, fun i _ => ha _ (inc_mem I i)⟩

theorem patch_extend (f : Family d n) (I : Support (Fin n))
    {v : Row (Fin (Fintype.card (Subtype I)))} (hv : (f.subfamily (inc I)).Global v) :
    ∃ r, f.data I r ∧ ∀ i, r (inc I i) = v i := by
  let r (i : Fin n) := if h : I i then v (Fintype.equivFin _ ⟨i,h⟩) else 0
  have he (i) : r (inc I i) = v i := by
    rw [show r _ = _ from dif_pos (inc_mem I i)]
    simp [inc]
  exact ⟨r,(f.patch_global I r).mp (by simpa only [he] using hv),he⟩

theorem Free.of_span_bound {f : Family d n} {b : Fin k → Row (Fin n)}
    (hi : f.Free b) {m : ℕ} (z : Fin m → Row (Fin n))
    (h : ∀ l, Span (layers z) (fun _ => True) (b l)) : k ≤ m := by
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => hj.trans_le (f.grows j)
  have he := eventually_all.mpr fun l => (span_iff _ _ _ u f.p f.prime big).mp (h l)
  obtain ⟨j,hj,hf⟩ := (he.and hi).exists
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  letI : NeZero (f.p j) := ⟨(f.prime j).ne_zero⟩
  choose w hw using hj
  have hh (l i) : (b l i : ZMod (f.p j)) = w l none +
      ∑ t, w l (some t) * (z t i : ZMod (f.p j)) := by
    simpa [layers,extra,Fintype.sum_option] using hw l i trivial
  let T := fun (a : Fin k → ZMod (f.p j)) (l : Fin m) => ∑ r, a r * w r (some l)
  have decomp (a : Fin k → ZMod (f.p j)) (i : Fin n) :
      ∑ r, a r * (b r i : ZMod (f.p j)) =
      (∑ r, a r * w r none) + ∑ l, T a l * (z l i : ZMod (f.p j)) := by
    simp only [hh,T,mul_add,mul_sum,sum_mul,mul_assoc,sum_add_distrib]
    rw [sum_comm (s := univ) (t := univ)
      (f := fun r l => a r * (w r (some l) * (z l i : ZMod (f.p j))))]
  have inj : Function.Injective T := by
    intro a a' eq
    have hv (l : Fin m) : T (fun r => a r - a' r) l = 0 := by
      simp only [T,sub_mul,sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun eq l)
    have hm := hf (-(∑ r, (a r - a' r) * w r none)) (fun r => a r - a' r)
      (fun i => by rw [decomp]; simp [hv])
    exact funext fun r => sub_eq_zero.mp (hm.2 r)
  have hc := Fintype.card_le_of_injective T inj
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  by_contra! gt
  exact (pow_lt_pow_right₀ (Fintype.one_lt_card (α:=ZMod (f.p j))) gt).not_ge hc

theorem Base.lower_two {f : Family d n} (B : Base f k) {x : Row (Fin n)}
    (hx : f.Global x) {i j t : Fin n} (h₁ : x i < x j) (h₂ : x j < x t) : 2 ≤ k := by
  letI : Nontrivial (Fin n) := ⟨i,j,fun he => h₁.ne (by rw [he])⟩
  have hp := B.positive
  by_contra! h
  obtain rfl : k = 1 := by omega
  obtain ⟨s,hs,v,hv⟩ := f.third_level x i j t h₁ h₂
  obtain ⟨c,a,ha⟩ := B.span x hx
  obtain ⟨e,w,hw⟩ := B.span s hs
  apply hv
  simp only [area,ha,hw,Fin.sum_univ_one]
  ring

theorem rank_two_patch (f : Family (d+1) n) (b : Fin k → Row (Fin n))
    (I : Support (Fin n)) (x r : Row (Fin n))
    (linear : ∀ l, ∃ a c : ℤ, ∀ i, I i → b l i = a*x i+c)
    (hx : f.Global x) (hr : f.data I r) (ng : ¬ Span (layers b) I r)
    (bad : ¬ f.TwoGain b I)
    (levels : ∃ i j t, I i ∧ I j ∧ I t ∧ x i < x j ∧ x j < x t) :
    Nonempty (Base (f.subfamily (inc I)) 2) := by
  obtain ⟨i,j,t,hi,hj,ht,hij,hjt⟩ := levels
  let e := Fintype.equivFin (Subtype I)
  let X := fun i => x (inc I i)
  let R := fun i => r (inc I i)
  obtain ⟨m,⟨B⟩⟩ := (f.subfamily (inc I)).integral_base (e ⟨i,hi⟩)
  have hx' : (f.subfamily (inc I)).Global X :=
    (f.patch_global I x).mpr (restrict hx (fun _ _ => trivial))
  have hm := B.lower_two hx' (i:=e ⟨i,hi⟩) (j:=e ⟨j,hj⟩) (t:=e ⟨t,ht⟩)
    (by simpa [X,e] using hij) (by simpa [X,e] using hjt)
  have upper : m ≤ 2 := by
    refine B.free.of_span_bound ![X,R] ?_
    intro l
    obtain ⟨v,hv,he⟩ := f.patch_extend I (B.mem l)
    have via : Span (extra (layers b) r) I v := by
      by_contra hn
      exact bad ⟨r,v,hr,hv,ng,hn⟩
    obtain ⟨D,hD,a,ha⟩ := via
    choose w z hw using linear
    let A := ∑ l, a (some (some l)) * w l
    let C := a (some none) + ∑ l, a (some (some l)) * z l
    refine ⟨D,hD,fun u => u.elim C ![A,a none],?_⟩
    intro y _
    have ey := ha (inc I y) (inc_mem I y)
    have arr (a) := hw a (inc I y) (inc_mem I y)
    rw [he] at ey
    rw [ey]
    simp [Fintype.sum_option,Fin.sum_univ_two,layers,extra,arr,X,R,A,C,
      mul_add,sum_add_distrib,sum_mul,mul_assoc]
    ring
  obtain rfl : m = 2 := by omega
  exact ⟨B⟩

assert_kernel_only patch_global
assert_kernel_only patch_extend
assert_kernel_only Free.of_span_bound
assert_kernel_only Base.lower_two
assert_kernel_only rank_two_patch
end Zakharov.Family
