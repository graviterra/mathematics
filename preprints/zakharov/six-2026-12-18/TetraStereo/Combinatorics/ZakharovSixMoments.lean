import TetraStereo.Combinatorics.ZakharovSixTrace
import TetraStereo.Combinatorics.ZakharovSixPack

/-!
# Transfer of the trace to every admissible replacement

A deficient evaluation matrix in order below r has a nonzero left
annihilator. Lifting its coefficients and the points requires only
finitely many monomial identities. The prime congruences give an exact
equality on applying the presentation map.
-/

namespace Zakharov.Six
open Filter EmptySimplex.Contraction
variable {K : Type} [Field K] [CharZero K] {n r h k : ℕ}

def Moments (Y : Fin n → Fin r → K) (w : Fin n → K) : Prop :=
  ∀ (m : Fin r) (l : Fin m.val → Fin r), ∑ i, w i * ∏ a, Y i (l a) = 0

namespace PrimeModel
variable (M : PrimeModel K)
include M

theorem trace {Y : Fin n → Fin r → K} (ha : Plain Y)
    {w : Fin n → K} (hw : Moments Y w) (hn : w ≠ 0) : n = 2 ^ r := by
  obtain ⟨Z, hz⟩ := M.lift_points Y
  choose W hW using fun i => M.onto (w i)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have ne : ∀ᶠ j in (M.u : Filter ℕ), W i j ≠ 0 := by
    refine (M.u.em (fun j => W i j = 0)).resolve_left fun h => hi ?_
    exact (hW i).symm.trans ((M.vanishes _).mpr h)
  have ev : ∀ᶠ j in (M.u : Filter ℕ), ∀ (m : Fin r) (l : Fin m.val → Fin r),
      ∑ b, W b j * ∏ a, Z j b (l a) = 0 := by
    refine eventually_all.mpr fun m => eventually_all.mpr fun l => ?_
    let x : ∀ j, ZMod (M.p j) := ∑ b, W b * ∏ a, (fun j => Z j b (l a))
    have he : M.φ x = 0 := by
      simpa only [x, map_sum, map_mul, map_prod, hW, hz] using hw m l
    simpa only [x, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply] using (M.vanishes x).mp he
  have kill : ∀ᶠ j in (M.u : Filter ℕ), Kills (Z j) (fun i => W i j) r := by
    refine ev.mono fun j hj l hl => ?_
    let m : Fin r := ⟨l.length, by omega⟩
    have h := hj m l.get
    have he (x : Fin r → ZMod (M.p j)) : mon l x = ∏ a : Fin l.length, x (l.get a) := by
      have e := List.map_ofFn (f := l.get) (g := x)
      rw [List.ofFn_get] at e
      rw [mon, e, List.prod_ofFn]
      rfl
    simp only [he]
    exact h
  have eq : M.φ ((n : ∀ j, ZMod (M.p j)) - 2 ^ r) = 0 := by
    apply (M.vanishes _).mpr
    refine ((M.reverse_transfer hz ha).and (kill.and ne)).mono fun j hj => ?_
    letI : Fact (M.p j).Prime := ⟨M.prime j⟩
    have e := trace_card hj.1 hj.2.1 (fun h => hj.2.2 (congrFun h i))
    simpa only [Pi.sub_apply, Pi.natCast_apply, Pi.pow_apply, Pi.ofNat_apply, sub_eq_zero,
      Fintype.card_fin] using e
  rw [map_sub, map_natCast, map_pow, map_ofNat, sub_eq_zero] at eq
  exact_mod_cast eq

/-- No nonzero weighting of an admissible array of size at least 97
annihilates all degree at most five monomials. -/
theorem quintic {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin k → K}
    (hd : h+k = 6) (hn : 97 ≤ n) (ha : Admissible X Y)
    (w : Fin n → K) (hw : Moments (fun i => pack (X i) (Y i)) w) : w = 0 := by
  by_contra ne
  have e := M.trace ha.packed hw ne
  rw [hd] at e
  omega

end PrimeModel
end Zakharov.Six
