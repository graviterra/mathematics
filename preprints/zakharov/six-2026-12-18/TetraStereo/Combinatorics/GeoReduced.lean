import TetraStereo.Combinatorics.WideLocal

/-!
# A single comparison over the union of supports with a fixed mean

The labels are finite even though the comparison lengths are unbounded.
Choose one comparison per label appearing at the prescribed point, and
concatenate their left lists. A single comparison supplies all signed
coefficients on the right.
-/
namespace Zakharov.Family
open Finset
open scoped Classical
variable {n m d k : ℕ} {f : Family d n}
variable {X : Configuration (Fin n) m} {q : Fin m → ℤ} {w : Comparison (Fin n)}

def Centred (X : Configuration (Fin n) m) (q : Fin m → ℤ) (w : Comparison (Fin n)) :=
  (∀ j, w.agrees (fun i => X i j)) ∧ ∀ j, (∑ t, X (w.left t) j) = (w.len:ℤ)*q j

def reduced (X : Configuration (Fin n) m) (q : Fin m → ℤ) : Support (Fin n) :=
  fun i => ∃ w, Centred X q w ∧ w.imageSupport i

theorem Centred.on_reduced (hw : Centred X q w) : w.On (reduced X q) :=
  fun i => ⟨w,hw,i,rfl⟩

theorem Centred.balance (hw : Centred X q w) (j) :
    ∑ t, (X (w.left t) j - q j) = 0 := by
  rw [sum_sub_distrib, hw.2 j, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_self]

theorem Centred.signed (hw : Centred X q w) (j) :
    ∑ t, w.coeff t * X (w.right t) j = q j := by
  obtain ⟨i,_,_⟩ := w.mixed
  have pos : 0 < w.len := Nat.zero_lt_of_lt i.isLt
  apply mul_left_cancel₀ (show (w.len : ℤ) ≠ 0 by positivity)
  exact (hw.1 j).symm.trans (hw.2 j)

/-- Turn any finite balanced list and a signed representation supported
on it into a comparison at the prescribed point. -/
theorem balanced_comparison {ι τ : Type} [Fintype ι] [Fintype τ]
    (L : ι → Fin n) (mix : ∃ a b, L a ≠ L b)
    (bal : ∀ j, ∑ t, (X (L t) j - q j) = 0)
    (R : τ → Fin n) (support : ∀ t, ∃ i, L i = R t)
    (c : τ → ℤ) (mass : ∑ t, c t = 1)
    (right : ∀ j, ∑ t, c t * X (R t) j = q j) :
    ∃ w, Centred X q w ∧ ∀ i, w.imageSupport i ↔ ∃ t, L t = i := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨a,b,hab⟩ := mix
  have mixed : ∃ i j, L (e i) ≠ L (e j) :=
    ⟨e.symm a,e.symm b,by simpa using hab⟩
  have supp (t) : ∃ i, L (e i) = R t := by
    obtain ⟨i,hi⟩ := support t
    exact ⟨e.symm i,by simpa using hi⟩
  let w : Comparison (Fin n) := ⟨Fintype.card ι,fun t => L (e t),mixed,τ,R,supp,c,mass⟩
  have avg (j) : (∑ t, X (w.left t) j) = (w.len : ℤ) * q j := by
    change (∑ t, X (L (e t)) j) = (Fintype.card ι : ℤ) * q j
    rw [e.sum_comp (fun t => X (L t) j)]
    simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_eq_zero] using bal j
  refine ⟨w,⟨fun j => ?_,avg⟩,fun i => ?_⟩
  · change (∑ t, X (w.left t) j) = (w.len : ℤ) * ∑ t, c t * X (R t) j
    rw [avg,right]
  · constructor
    · rintro ⟨t,rfl⟩
      exact ⟨e t,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨e.symm t,by change L (e (e.symm t)) = _; simp⟩

theorem reduced_comparison (X : Configuration (Fin n) m) (q : Fin m → ℤ)
    (occ : ∃ w, Centred X q w) :
    ∃ w, w.imageSupport = reduced X q ∧ Centred X q w := by
  obtain ⟨v,hv⟩ := occ
  let I := Subtype (reduced X q)
  have each (i : I) : ∃ w, Centred X q w ∧ w.imageSupport i.val := i.property
  choose W hW hI using each
  let Ω := Σ i : I, Fin (W i).len
  let L : Ω → Fin n := fun t => (W t.1).left t.2
  have onto (i) : (∃ t, L t = i) ↔ reduced X q i := by
    constructor
    · rintro ⟨⟨j,t⟩,rfl⟩
      exact (hW j).on_reduced t
    · intro hi
      obtain ⟨t,ht⟩ := hI ⟨i,hi⟩
      exact ⟨⟨⟨i,hi⟩,t⟩,ht⟩
  have mix : ∃ i j, L i ≠ L j := by
    obtain ⟨a,b,ne⟩ := v.mixed
    obtain ⟨i,hi⟩ := (onto _).mpr (hv.on_reduced a)
    obtain ⟨j,hj⟩ := (onto _).mpr (hv.on_reduced b)
    exact ⟨i,j,by rwa [hi,hj]⟩
  have supp (t) : ∃ i, L i = v.right t := by
    obtain ⟨j,hj⟩ := v.support t
    rw [←hj]
    exact (onto _).mpr (hv.on_reduced j)
  have bal (j) : ∑ t, (X (L t) j - q j) = 0 := by
    unfold Ω L
    rw [Fintype.sum_sigma]
    exact sum_eq_zero (fun i _ => (hW i).balance j)
  obtain ⟨w,hw,im⟩ := balanced_comparison L mix bal v.right supp v.coeff v.mass hv.signed
  exact ⟨w,funext fun i => propext ((im i).trans (onto i)),hw⟩

theorem Base.reduced_gain (B : Base f k) (X : Configuration (Fin n) m) (q : Fin m → ℤ)
    (back : ∀ l, Generated X (reduced X q) (B.b l))
    (occ : ∃ w, Centred X q w) :
    ∃ r, f.data (reduced X q) r ∧ ¬ Generated (fun i j => B.b j i) (reduced X q) r := by
  obtain ⟨w,he,hw⟩ := reduced_comparison X q occ
  rw [← he]
  exact f.forced_gain w (fun l => (back l).agrees hw.on_reduced hw.1)

assert_kernel_only balanced_comparison
assert_kernel_only reduced_comparison
assert_kernel_only Base.reduced_gain
end Zakharov.Family
