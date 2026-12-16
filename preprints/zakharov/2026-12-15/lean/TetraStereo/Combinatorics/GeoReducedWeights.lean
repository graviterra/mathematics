import TetraStereo.Combinatorics.GeoReduced

/-!
# Adjoining any other positive average at a fixed point

A new left list need not itself carry a signed representation. One
existing comparison at the same point supplies it. Alternatively the
point may be occupied, and a single extra copy of it suffices.
-/
namespace Zakharov.Family
open Finset
open scoped Classical
variable {n m : ℕ} {X : Configuration (Fin n) m} {q : Fin m → ℤ}

theorem reduced_of_list {ι : Type} [Fintype ι] (L : ι → Fin n)
    (bal : ∀ j, ∑ t, (X (L t) j - q j) = 0)
    (occ : ∃ w, Centred X q w) : ∀ t, reduced X q (L t) := by
  obtain ⟨v,hv⟩ := occ
  let A : Fin v.len ⊕ ι → Fin n := Sum.elim v.left L
  have mix : ∃ i j, A i ≠ A j := by
    obtain ⟨i,j,ne⟩ := v.mixed
    exact ⟨.inl i,.inl j,ne⟩
  have balance (j) : ∑ t, (X (A t) j - q j) = 0 := by
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) (hv.balance j) (bal j)).trans (zero_add _)
  have supp (t) : ∃ i, A i = v.right t := by
    obtain ⟨i,hi⟩ := v.support t
    exact ⟨.inl i,hi⟩
  obtain ⟨w,hw,im⟩ := balanced_comparison A mix balance v.right supp v.coeff v.mass hv.signed
  exact fun t => ⟨w,hw,(im _).mpr ⟨.inr t,rfl⟩⟩

theorem reduced_present_list {ι : Type} [Fintype ι] (L : ι → Fin n)
    (bal : ∀ j, ∑ t, (X (L t) j - q j) = 0)
    {a : Fin n} (ha : X a = q) (ne : ∃ t, L t ≠ a) :
    reduced X q a ∧ ∀ t, reduced X q (L t) := by
  let A : Unit ⊕ ι → Fin n := Sum.elim (fun _ => a) L
  obtain ⟨b,hb⟩ := ne
  have mix : ∃ i j, A i ≠ A j := ⟨.inr b,.inl (),hb⟩
  have balance (j) : ∑ t, (X (A t) j - q j) = 0 := by
    simp only [Fintype.sum_sum_type,A,Sum.elim_inl,Sum.elim_inr,ha,sub_self,
      sum_const_zero,bal,zero_add]
  obtain ⟨w,hw,im⟩ := balanced_comparison A mix balance (fun _ : Unit => a)
    (fun _ => ⟨.inl (),rfl⟩) (fun _ => 1) (by simp) (fun _ => by simp [ha])
  exact ⟨⟨w,hw,(im _).mpr ⟨.inl (),rfl⟩⟩,fun t => ⟨w,hw,(im _).mpr ⟨.inr t,rfl⟩⟩⟩

private theorem expand_weights (θ : Fin n → ℕ)
    (bal : ∀ j, ∑ i, (θ i : ℤ) * (X i j - q j) = 0) (j) :
    ∑ t : (Σ i, Fin (θ i)), (X t.1 j - q j) = 0 := by
  rw [Fintype.sum_sigma]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using bal j

theorem reduced_of_weights (θ : Fin n → ℕ)
    (bal : ∀ j, ∑ i, (θ i : ℤ) * (X i j - q j) = 0)
    (occ : ∃ w, Centred X q w) (i : Fin n) (pos : 0 < θ i) : reduced X q i :=
  reduced_of_list (fun t : Σ i, Fin (θ i) => t.1) (expand_weights θ bal) occ ⟨i,⟨0,pos⟩⟩

theorem reduced_of_present (θ : Fin n → ℕ)
    (bal : ∀ j, ∑ i, (θ i : ℤ) * (X i j - q j) = 0)
    {a : Fin n} (ha : X a = q) (ne : ∃ b, 0 < θ b ∧ b ≠ a) :
    reduced X q a ∧ ∀ i, 0 < θ i → reduced X q i := by
  obtain ⟨b,hb,ne⟩ := ne
  obtain ⟨h,h'⟩ := reduced_present_list (fun t : Σ i, Fin (θ i) => t.1)
    (expand_weights θ bal) ha ⟨⟨b,⟨0,hb⟩⟩,ne⟩
  exact ⟨h,fun i hi => h' ⟨i,⟨0,hi⟩⟩⟩

assert_kernel_only reduced_of_list
assert_kernel_only reduced_present_list
assert_kernel_only reduced_of_weights
assert_kernel_only reduced_of_present
end Zakharov.Family
