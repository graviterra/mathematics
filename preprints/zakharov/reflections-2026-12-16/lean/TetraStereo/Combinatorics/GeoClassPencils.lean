import TetraStereo.Combinatorics.GeoClassTrio

/-!
# Normalizing the residual height on each of three patches

A fixed row on each patch outside the base span selects one direction.
Every remaining bounded test on every smaller support is represented by
a single complementary height and the enlarged base on that patch.
-/
namespace Zakharov.Family
open Filter Finset Specialize
open scoped Classical
variable {d n : ℕ}

def Pencil (f : Family (d+2) n) (b : Fin d → Row (Fin n)) (S : Fin 3 → Support (Fin n))
    (T : Fin 3 → Row (Fin n)) (j : ℕ) (v : Fin 3 → Fin n → ZMod (f.p j)) :=
  (∃ (Y : Fin 2 → Fin n → ZMod (f.p j)) (c : Fin 2 → ZMod (f.p j))
      (H : Fin 3 → Fin n → ZMod (f.p j)) (a : Fin 3 → Option (Fin d) → ZMod (f.p j)),
    (∀ g I, OnLines I Y c (H g)) ∧
    (∀ g I (s : ZMod (f.p j)), OnLines I Y c (fun i => s*v g i)) ∧
    (∀ I, ∀ r : Row (Fin n),
      (∃ (c : ZMod (f.p j)) (a : Fin (d+2) → ZMod (f.p j)),
        ∀ i, I i → (r i : ZMod (f.p j)) = c + ∑ k, a k * f.X j i k) →
      Triple.Mix (layers b) I (H 0) (v 0) (fun i => (r i : ZMod (f.p j)))) ∧
    (∀ g i, S g i → (T g i : ZMod (f.p j)) = H g i + ∑ k, a g k * layers b k i)) ∧
  (∀ g I, (∀ i, I i → S g i) → ∀ r : Row (Fin n),
    (∃ (c : ZMod (f.p j)) (a : Fin (d+2) → ZMod (f.p j)),
      ∀ i, I i → (r i : ZMod (f.p j)) = c + ∑ k, a k * f.X j i k) →
    Via (extra (layers b) (T g)) (v g) I r)

theorem pencils (f : Family (d+2) n) (b : Fin d → Row (Fin n))
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0)
    (S : Fin 3 → Support (Fin n)) (T : Fin 3 → Row (Fin n))
    (ht : ∀ g, f.data (S g) (T g)) (ng : ∀ g, ¬ Span (layers b) (S g) (T g)) :
    ∀ᶠ j in (u : Filter ℕ), ∃ v, f.Pencil b S T j v := by
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => lt_of_lt_of_le hj (f.grows j)
  have miss (g : Fin 3) : ∀ᶠ j in (u : Filter ℕ), ¬ ModSpan (f.p j) (layers b) (S g) (T g) :=
    Ultrafilter.eventually_not.mpr (mt (span_iff _ _ _ u f.p f.prime big).mpr (ng g))
  have he := eventually_all.mpr (fun g => (f.affine _ _).mp (ht g))
  refine ((f.complements b h hi).and (he.and (eventually_all.mpr miss))).mono ?_
  rintro j ⟨⟨y,hy⟩,hj,nj⟩
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  have full (I : Support (Fin n)) (r : Row (Fin n))
      (hr : ∃ (c : ZMod (f.p j)) (a : Fin (d+2) → ZMod (f.p j)),
        ∀ i, I i → (r i : ZMod (f.p j)) = c + ∑ k, a k * f.X j i k) :
      ∃ p q : ZMod (f.p j), ∃ A : Option (Fin d) → ZMod (f.p j),
        ∀ i, I i → (r i : ZMod (f.p j)) = p*y 0 i + q*y 1 i + ∑ k, A k * layers b k i := by
    obtain ⟨c,a,ha⟩ := hr
    obtain ⟨t,e,w,hw⟩ := hy (fun i => c + ∑ k, a k * f.X j i k) ⟨c,a,fun _ => rfl⟩
    refine ⟨t 0,t 1,fun k => k.elim e w,fun i hI => ?_⟩
    rw [ha i hI,hw]
    simp [layers,extra,Fin.sum_univ_two]
  choose a b' A ha using fun g => full (S g) (T g) (hj g)
  have nz (g : Fin 3) : a g ≠ 0 ∨ b' g ≠ 0 := by
    by_contra! hn
    exact nj g ⟨A g,fun i hI => by simpa [hn.1,hn.2] using ha g i hI⟩
  obtain ⟨Y,Z,c,d',v,hv,hh,hw⟩ := normalize_three (y 0) (y 1) a b' nz
  let H (g : Fin 3) (i : Fin n) := a g*y 0 i+b' g*y 1 i
  refine ⟨v,⟨![Y,Z],![c,d'],H,A,?_,?_,?_,ha⟩,?_⟩
  · intro g I
    rcases hh g with ⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩
    · exact Or.inl ⟨0,t,fun i _ => ht i⟩
    · exact Or.inl ⟨1,t,fun i _ => ht i⟩
    · exact Or.inr ⟨t,fun i _ => by simpa [H,Fin.sum_univ_two] using ht i⟩
  · intro g I s
    rcases hv g with h₁|h₂
    · rw [h₁]; exact Or.inl ⟨0,s,fun _ _ => rfl⟩
    · rw [h₂]; exact Or.inl ⟨1,s,fun _ _ => rfl⟩
  · intro I r hr
    obtain ⟨p,q,D,hD⟩ := full I r hr
    obtain ⟨r',s,hs⟩ := hw 0 p q
    exact ⟨r',s,D,fun i hi => (hD i hi).trans (by rw [hs])⟩
  · intro g I hI r hr
    obtain ⟨p,q,D,hD⟩ := full I r hr
    obtain ⟨r',s,hs⟩ := hw g p q
    apply Specialize.decompose (Y := H g) (A g) D r' s (fun i hi => ha g i (hI i hi))
    intro i hi
    rw [hD i hi,hs]

assert_kernel_only pencils
end Zakharov.Family
