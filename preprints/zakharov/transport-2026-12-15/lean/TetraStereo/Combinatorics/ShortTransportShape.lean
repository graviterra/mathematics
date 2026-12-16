import TetraStereo.Combinatorics.ShortTransportSwitch

/-!
# Realizations with a limited number of free entries

Allow the same free entry to occur at arbitrarily many positions.
All other entries must be bounded integer constants. The transfer
uses the given number of free entries, without charging for repeats.
-/
namespace Zakharov.Transport
open Short
variable {K F : Type} [Field K] [Field F] {k m r : ℕ}

def Entries (X : Fin m → Fin 5 → K) (u : Fin r → K) : Prop :=
  ∀ i j, (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ X i j = (z : K)) ∨ ∃ l, X i j = u l

def restricted (K : Type) [Field K] (m r : ℕ) : Prop :=
  ∃ (T : Tree 126 5 (Fin m)) (X : Fin m → Fin 5 → K) (u : Fin r → K),
    T.fits X ∧ Entries X u

theorem restricted.feasible {K : Type} [Field K] (h : restricted K m r) :
    Short.feasible K m := by
  obtain ⟨T,X,_,ht,_⟩ := h
  exact realization.mp ⟨T,X,ht⟩

theorem move_entries (R : Chain K F) {X : Fin m → Fin 5 → K}
    {u : Fin r → K} {v : Fin r → F} (h : Entries X u)
    (hw : ∀ l, R.rel 0 (u l) (v l))
    (hr : ∀ z : ℤ, z.natAbs ≤ 2^2685 → R.rel 0 (z : K) (z : F))
    (ok : R.Sound 6000) :
    ∃ Y : Fin m → Fin 5 → F, Last.RowsTransfer X Y ∧ Entries Y v := by
  have entry (i : Fin m) (j : Fin 5) : ∃ y : F, R.rel 0 (X i j) y ∧
      ((∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ y = (z : F)) ∨ ∃ l, y = v l) := by
    rcases h i j with ⟨z,hz,e⟩|⟨l,e⟩
    · exact ⟨z,e.symm ▸ hr z hz,.inl ⟨z,hz,rfl⟩⟩
    · exact ⟨v l,e.symm ▸ hw l,.inr ⟨l,rfl⟩⟩
  choose Y hy ey using entry
  exact ⟨Y,rows R X Y hy hr ok,ey⟩

theorem restricted.switch [Finite K] [Infinite F] [IsAlgClosed F]
    (hs : Faithful K (depth k)) (ht : Faithful F (depth k))
    (hk : r ≤ k) (h : restricted K m r) : restricted F m r := by
  obtain ⟨T,X,u,hx,h⟩ := h
  let R := sameIntegers K F
  have ok : R.Sound (depth r) := by
    rintro _ _ ⟨z,hz,rfl,rfl⟩
    have h := hz.trans (height_mono (depth_mono hk))
    exact (hs z h).trans (ht z h).symm
  obtain ⟨S,os,sub,w,hw⟩ := extend R ok u
  obtain ⟨Y,tr,ey⟩ := move_entries S h hw
    (fun z hz => sub _ _ ⟨z,by simpa only [height,pow_zero,mul_one] using hz,rfl,rfl⟩) os
  exact ⟨T,Y,w,tr.fit T le_rfl id hx,ey⟩

assert_kernel_only move_entries
assert_kernel_only restricted.switch
#print axioms Zakharov.Transport.restricted.switch
end Zakharov.Transport
