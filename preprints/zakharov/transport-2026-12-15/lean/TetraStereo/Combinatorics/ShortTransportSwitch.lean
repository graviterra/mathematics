import TetraStereo.Combinatorics.ShortTransportTuple
import TetraStereo.Combinatorics.ShortTransportMatrix

/-!
# Switching characteristics

Both fields need only preserve small nonzero integers. In particular
the target can also have positive characteristic. The realization
uses one tuple for all restrictions of the tree.
-/
namespace Zakharov.Transport
open Short
variable {K F : Type} [Field K] [Field F] {k t m p : ℕ}

def Faithful (K : Type) [Field K] (t : ℕ) : Prop :=
  ∀ z : ℤ, z.natAbs ≤ height t → ((z : K) = 0 ↔ z = 0)

theorem faithful_prime (K : Type) [Field K] [CharP K p] (hp : height t < p) :
    Faithful K t := by
  intro z hz
  refine ⟨fun h => ?_,fun h => by rw [h,Int.cast_zero]⟩
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((CharP.intCast_eq_zero_iff K p _).mp h) (by simpa using hz.trans_lt hp)

theorem faithful_zero (K : Type) [Field K] [CharZero K] (t : ℕ) :
    Faithful K t := fun _ _ => Int.cast_eq_zero

theorem bridge [Finite K] [Infinite F] [IsAlgClosed F]
    (hs : Faithful K (depth k)) (ht : Faithful F (depth k))
    (hk : m*5 ≤ k) (X : Fin m → Fin 5 → K) :
    ∃ Y : Fin m → Fin 5 → F, Last.RowsTransfer X Y := by
  let J := Fin m × Fin 5
  let e := Fintype.equivFin J
  let R := sameIntegers K F
  have ok : R.Sound (depth (Fintype.card J)) := by
    rintro _ _ ⟨z,hz,rfl,rfl⟩
    have h := hz.trans (height_mono (depth_mono (show Fintype.card J ≤ k by simpa [J] using hk)))
    exact (hs z h).trans (ht z h).symm
  obtain ⟨S,os,sub,w,hw⟩ := extend R ok (fun i => X (e.symm i).1 (e.symm i).2)
  refine ⟨fun i j => w (e (i,j)),rows S _ _ ?_ ?_ os⟩
  · intro i j
    simpa using hw (e (i,j))
  · intro z hz
    exact sub _ _ ⟨z,by simpa only [height,pow_zero,mul_one] using hz,rfl,rfl⟩

theorem change_field [Finite K] [Infinite F] [IsAlgClosed F]
    (hs : Faithful K (depth k)) (ht : Faithful F (depth k))
    (hk : m*5 ≤ k) (hm : feasible K m) : feasible F m := by
  obtain ⟨T,X,hX⟩ := realization.mpr hm
  obtain ⟨Y,tr⟩ := bridge hs ht hk X
  exact realization.mp ⟨T,Y,tr.fit T le_rfl id hX⟩

assert_kernel_only faithful_prime
assert_kernel_only bridge
assert_kernel_only change_field
#print axioms Zakharov.Transport.change_field
end Zakharov.Transport
