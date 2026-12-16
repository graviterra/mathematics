import TetraStereo.Combinatorics.GeoPlaneBase

/-!
# Affine rank bound and exact sizes through dimension one
-/
namespace Zakharov
open Filter Finset
open scoped Classical
variable {n k d : ℕ}

theorem Family.Free.dim_le {f : Family d n} {b : Fin k → Row (Fin n)}
    (hi : f.Free b) (h : ∀ l, f.Global (b l)) : k ≤ d := by
  have he := eventually_all.mpr fun l => (f.affine _ _).mp (h l)
  obtain ⟨j,hj,hf⟩ := (he.and hi).exists
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  letI : NeZero (f.p j) := ⟨(f.prime j).ne_zero⟩
  choose C w hw using hj
  let T := fun (a : Fin k → ZMod (f.p j)) (l : Fin d) => ∑ r, a r * w r l
  have decomp (a : Fin k → ZMod (f.p j)) (i : Fin n) :
      ∑ r, a r * (b r i : ZMod (f.p j)) =
      (∑ r, a r * C r) + ∑ l, T a l * f.X j i l := by
    simp only [fun r => hw r i trivial,T,mul_add,mul_sum,sum_mul,mul_assoc,sum_add_distrib]
    rw [sum_comm (s := univ) (t := univ) (f := fun r l => a r * (w r l * f.X j i l))]
  have inj : Function.Injective T := by
    intro a a' eq
    have hv (l : Fin d) : T (fun r => a r - a' r) l = 0 := by
      simp only [T,sub_mul,sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun eq l)
    have hm := hf (-(∑ r, (a r - a' r) * C r)) (fun r => a r - a' r)
      (fun i => by rw [decomp]; simp [hv])
    exact funext fun r => sub_eq_zero.mp (hm.2 r)
  have hc := Fintype.card_le_of_injective T inj
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  by_contra! gt
  exact (pow_lt_pow_right₀ (Fintype.one_lt_card (α:=ZMod (f.p j))) gt).not_ge hc

theorem extremal_family (d : ℕ) : Nonempty (Family d (L d)) := by
  obtain ⟨A,hA⟩ := lAttained d
  obtain ⟨M,hM⟩ := eventual_reduction hA
  apply family_iff.mpr
  intro m
  obtain ⟨p,le,hp⟩ := Nat.exists_infinite_primes (max m M)
  exact ⟨p,le_trans (le_max_left _ _) le,hp,_,hM p (le_trans (le_max_right _ _) le) hp⟩

theorem Family.zero (f : Family 0 n) : n ≤ 1 := by
  letI : Fact (f.p 0).Prime := ⟨f.prime 0⟩
  simpa using EmptySimplex.Contraction.weak_bound (f.hollow 0)

theorem L_zero : L 0 = 1 := by
  obtain ⟨f⟩ := extremal_family 0
  exact le_antisymm f.zero (L_positive _)

theorem stable_zero : Stabilizes 0 := by
  apply test_dimension
  intro f
  exact f.zero.trans (L_positive _)

theorem L_one : L 1 = 2 := by
  have le := dimension_step 0
  change 2 * L 0 ≤ L 1 at le
  rw [L_zero] at le
  by_contra! ne
  obtain ⟨f⟩ := extremal_family 1
  obtain ⟨b,hb,hi⟩ := f.plane stable_zero (by rw [L_zero]; omega)
  have := hi.dim_le hb
  omega

assert_kernel_only Family.Free.dim_le
assert_kernel_only extremal_family
assert_kernel_only L_zero
assert_kernel_only stable_zero
assert_kernel_only L_one
end Zakharov
