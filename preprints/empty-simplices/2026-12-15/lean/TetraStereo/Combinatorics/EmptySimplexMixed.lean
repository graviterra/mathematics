import TetraStereo.Combinatorics.EmptySimplexGeometry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Prime.Basic

/-!
# Arbitrary invariant factors in the sharp rank-two construction

For L dividing M, write α : ℤ/L → ℤ/M for multiplication by M/L on residue
representatives. On ZMod M × ZMod L, use finite evaluations x+iα(y) and one
extra evaluation Lx−α(y). Two finite zeros force y=0 when every positive
difference of indices is coprime to L. Any one finite zero forces Lx=0,
so a simultaneous extra zero also forces y=0. The same list works for every
prime power dividing the invariant factors.
-/

namespace EmptySimplexMixed

open Finset EmptySimplex

variable {L M p a b n : ℕ} [NeZero M] [NeZero L]

private theorem scale_lt (hd : L ∣ M) (x : ZMod L) : (M/L) * x.val < M := by
  calc
    _ < M/L * L := Nat.mul_lt_mul_of_pos_left x.val_lt
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hd) (NeZero.pos L))
    _ = M := Nat.div_mul_cancel hd

/-- Lift `y` from order L to order M by scaling by M/L. -/
def lift (hd : L ∣ M) : ZMod L →+ ZMod M where
  toFun y := ↑((M / L) * y.val)
  map_zero' := by simp
  map_add' y z := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast_of_lt (scale_lt hd (y+z)), ZMod.val_add (n := M),
      ZMod.val_natCast_of_lt (scale_lt hd y), ZMod.val_natCast_of_lt (scale_lt hd z),
      ZMod.val_add, ← Nat.mul_mod_mul_left, Nat.mul_add, Nat.div_mul_cancel hd]

theorem lift_injective (hd : L ∣ M) : Function.Injective (lift hd) := by
  intro x y he
  have hv := congrArg ZMod.val he
  change (↑((M/L)*x.val) : ZMod M).val = (↑((M/L)*y.val) : ZMod M).val at hv
  rw [ZMod.val_natCast_of_lt (scale_lt hd x), ZMod.val_natCast_of_lt (scale_lt hd y)] at hv
  exact ZMod.val_injective L (Nat.eq_of_mul_eq_mul_left
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hd) (NeZero.pos L)) hv)

private theorem finite_disjoint (hp : ∀ p : ℕ, p.Prime → p ∣ L → b ≤ p)
    {x : ZMod M} {y : ZMod L} (hd : L ∣ M) (hxy : (x,y) ≠ 0)
    {i j : Fin b} (hij : i.val < j.val)
    (hi : x + i.val • lift hd y = 0) (hj : x + j.val • lift hd y = 0) : False := by
  have hc : (j.val - i.val).Coprime L := by
    by_contra he
    obtain ⟨p, hp', hpd, hpL⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    have := Nat.le_of_dvd (show 0 < j.val - i.val by omega) hpd
    have := hp p hp' hpL
    omega
  have hle : j.val • y = i.val • y := by
    apply lift_injective hd
    rw [map_nsmul, map_nsmul]
    exact add_left_cancel (hj.trans hi.symm)
  have hy : y = 0 := by
    have hs : (j.val - i.val) • y = 0 := by
      rw [sub_nsmul _ hij.le, hle, add_neg_cancel]
    rw [nsmul_eq_mul, ← ZMod.coe_unitOfCoprime _ hc, Units.mul_right_eq_zero] at hs
    exact hs
  rw [hy, map_zero, smul_zero, add_zero] at hi
  exact hxy (Prod.ext hi hy)

private theorem infinity_disjoint {x : ZMod M} {y : ZMod L}
    (hd : L ∣ M) (hxy : (x,y) ≠ 0) {i : ℕ}
    (hi : x + i • lift hd y = 0) (hf : L • x - lift hd y = 0) : False := by
  have ha : L • lift hd y = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have hx : L • x = 0 := by
    have hh := congrArg (fun u => L • u) hi
    dsimp only at hh
    rw [smul_add, smul_comm L i, ha, smul_zero, add_zero, smul_zero] at hh
    exact hh
  have hy : y = 0 := lift_injective hd
    ((sub_eq_zero.mp hf).symm.trans (hx.trans (map_zero _).symm))
  rw [hy, map_zero, smul_zero, add_zero] at hi
  exact hxy (Prod.ext hi hy)

/-- Infinity then b finite evaluations. -/
def positions (hd : L ∣ M) (b : ℕ) (z : ZMod M × ZMod L) : Fin (b+1) → ZMod M :=
  Fin.cons (L • z.1 - lift hd z.2) (fun i : Fin b => z.1 + i.val • lift hd z.2)

private theorem positions_zero (hd : L ∣ M) : positions hd b 0 = 0 := by
  funext i
  cases i using Fin.cases <;> simp [positions]

private theorem positions_add (hd : L ∣ M) (z w : ZMod M × ZMod L) :
    positions hd b (z+w) = positions hd b z + positions hd b w := by
  funext i
  cases i using Fin.cases <;> simp [positions, smul_add] <;> abel

/-- At most one evaluation vanishes on a nonzero argument. -/
theorem distinct_zeros (hd : L ∣ M) (hp : ∀ p : ℕ, p.Prime → p ∣ L → b ≤ p)
    {z : ZMod M × ZMod L} (hz : z ≠ 0)
    {i j : Fin (b+1)} (hi : positions hd b z i = 0) (hj : positions hd b z j = 0) :
    i = j := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · rename_i j
    simp only [positions, Fin.cons_zero, Fin.cons_succ] at hi hj
    exact (infinity_disjoint hd hz hj hi).elim
  · rename_i i
    simp only [positions, Fin.cons_zero, Fin.cons_succ] at hi hj
    exact (infinity_disjoint hd hz hi hj).elim
  · rename_i i j
    simp only [positions, Fin.cons_succ] at hi hj
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (finite_disjoint hp hd hz h hi hj).elim
    · exact congrArg Fin.succ (Fin.ext h)
    · exact (finite_disjoint hp hd hz h hj hi).elim

/-- Opposite pairs at all evaluation positions. -/
def paired (hd : L ∣ M) (b : ℕ) :
    (ZMod M × ZMod L) →+ (Fin ((b+1)+(b+1)) → ZMod M) where
  toFun z := Fin.append (positions hd b z) (-(positions hd b z))
  map_zero' := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, positions_zero, neg_zero]
  map_add' z w := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Pi.neg_apply,
        positions_add, neg_add]

private theorem paired_degree (hd : L ∣ M) (z : ZMod M × ZMod L) :
    ∑ i, paired hd b z i = 0 := by
  change (∑ i, Fin.append (positions hd b z) (-positions hd b z) i) = 0
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, sum_neg_distrib, add_neg_cancel]

theorem paired_high (hd : L ∣ M) (hp : ∀ p : ℕ, p.Prime → p ∣ L → b ≤ p)
    {z : ZMod M × ZMod L} (hz : z ≠ 0) :
    b*M ≤ ∑ i, (paired hd b z i).val := by
  let miss (i : Fin (b+1)) := positions hd b z i = 0
  have hm : (univ.filter miss).card ≤ 1 := by
    apply card_le_one_iff.mpr
    exact fun {_ _} hi hj => distinct_zeros hd hp hz (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hc := card_filter_add_card_filter_not (s := univ) miss
  rw [card_univ, Fintype.card_fin] at hc
  have le : b ≤ (univ.filter fun i => ¬miss i).card := by omega
  change b*M ≤ ∑ i, (Fin.append (positions hd b z) (-positions hd b z) i).val
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.neg_apply]
  rw [← sum_add_distrib]
  refine (Nat.mul_le_mul_right M le).trans_eq ?_
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro i _
  rw [ZMod.neg_val]
  by_cases hi : positions hd b z i = 0
  · simp [miss, hi]
  · simp [miss, hi, Nat.add_sub_of_le (positions hd b z i).val_lt.le]

/-- The two invariant factors and the negative of their sum. -/
def extra (hd : L ∣ M) (z : ZMod M × ZMod L) : Fin 3 → ZMod M :=
  ![z.1, lift hd z.2, -(z.1 + lift hd z.2)]

private theorem extra_zero (hd : L ∣ M) : extra hd 0 = 0 := by
  funext i
  fin_cases i <;> simp [extra]

private theorem extra_add (hd : L ∣ M) (z w : ZMod M × ZMod L) :
    extra hd (z+w) = extra hd z + extra hd w := by
  funext i
  fin_cases i <;> simp [extra]
  abel

private theorem extra_degree (hd : L ∣ M) (z : ZMod M × ZMod L) :
    ∑ i, extra hd z i = 0 := by
  rw [Fin.sum_univ_three]
  simp [extra]
  abel

theorem extra_height (hd : L ∣ M) {z : ZMod M × ZMod L} (hz : z ≠ 0) :
    M ≤ ∑ i, (extra hd z i).val := by
  apply Nat.le_of_dvd _ (height_integral (extra_degree hd z))
  rw [Fin.sum_univ_three]
  simp [extra, ZMod.val_pos]
  by_cases hx : z.1 = 0
  · exact Or.inl (Or.inr (fun hy => hz (Prod.ext hx
      (lift_injective hd (hy.trans (map_zero _).symm)))))
  · exact Or.inl (Or.inl hx)

def augmented (hd : L ∣ M) (b : ℕ) :
    (ZMod M × ZMod L) →+ (Fin (((b+1)+(b+1))+3) → ZMod M) where
  toFun z := Fin.append (paired hd b z) (extra hd z)
  map_zero' := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;> simp [extra_zero]
  map_add' z w := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;> simp [extra_add]

private theorem augmented_degree (hd : L ∣ M) (z : ZMod M × ZMod L) :
    ∑ i, augmented hd b z i = 0 := by
  change (∑ i, Fin.append (paired hd b z) (extra hd z) i) = 0
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, paired_degree, extra_degree, add_zero]

theorem augmented_high (hd : L ∣ M) (hp : ∀ p : ℕ, p.Prime → p ∣ L → b ≤ p)
    {z : ZMod M × ZMod L} (hz : z ≠ 0) :
    (b+1)*M ≤ ∑ i, (augmented hd b z i).val := by
  change (b+1)*M ≤ ∑ i, (Fin.append (paired hd b z) (extra hd z) i).val
  rw [Fin.sum_univ_add, Nat.succ_mul]
  simp only [Fin.append_left, Fin.append_right]
  exact Nat.add_le_add (paired_high hd hp hz) (extra_height hd hz)

omit [NeZero L] in
private theorem realize (ha : 0 < a)
    (f : (ZMod M × ZMod L) →+ (Fin n → ZMod M))
    (tot : ∀ z, ∑ i, f z i = 0)
    (high : ∀ z, z ≠ 0 → a*M ≤ ∑ i, (f z i).val) :
    ∃ S : Simplex n, Clear S a ∧ S.D = M ∧ Nonempty ((ZMod M × ZMod L) ≃+ ↥S.H) := by
  let S : Simplex n :=
    { D := M
      pos := NeZero.pos M
      H := f.range
      degree := by
        intro c hc
        obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp hc
        exact tot z }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    by_contra hn
    have hh := high z hn
    rw [hz] at hh
    have h0 : a*M ≤ 0 := by simpa using hh
    exact (Nat.not_le_of_lt (Nat.mul_pos ha (NeZero.pos M))) h0
  refine ⟨S, (clear_iff S a).mpr ?_, rfl,
    ⟨AddEquiv.ofBijective f.rangeRestrict ⟨?_, f.rangeRestrict_surjective⟩⟩⟩
  · intro c hc hn
    obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp (show c ∈ f.range from hc)
    exact high z (fun he => hn (he ▸ map_zero f))
  · exact fun _ _ he => inj (congrArg Subtype.val he)

/-- Realize both invariant factors in even length. -/
theorem even (hd : L ∣ M) (ha : 2 ≤ a) (hp : ∀ p : ℕ, p.Prime → p ∣ L → a ≤ p) :
    ∃ S : Simplex (2*a+2), Clear S a ∧ S.D = M ∧
      Nonempty ((ZMod M × ZMod L) ≃+ ↥S.H) := by
  rw [show 2*a+2 = (a+1)+(a+1) by omega]
  exact realize (by omega) (paired hd a) (paired_degree hd) (fun _ hz => paired_high hd hp hz)

/-- Realize both invariant factors in odd length. -/
theorem odd (hd : L ∣ M) (ha : 2 ≤ a) (hp : ∀ p : ℕ, p.Prime → p ∣ L → a ≤ p+1) :
    ∃ S : Simplex (2*a+3), Clear S a ∧ S.D = M ∧
      Nonempty ((ZMod M × ZMod L) ≃+ ↥S.H) := by
  let b := a-1
  have hb : ∀ p : ℕ, p.Prime → p ∣ L → b ≤ p :=
    fun p hx hy => by
      have := hp p hx hy
      omega
  rw [show 2*a+3 = ((b+1)+(b+1))+3 by omega]
  apply realize (by omega) (augmented hd b) (augmented_degree hd)
  intro z hz
  rw [show a = b+1 by omega]
  exact augmented_high hd hb hz

/-- Every prime dividing the smaller invariant factor gives two independent
elements of order p. The ambient denominator can be arbitrary. -/
theorem plane [NeZero p] {S : Simplex n} (hd : L ∣ M) (hp : p ∣ L)
    (e : (ZMod M × ZMod L) ≃+ ↥S.H) : Plane S p := by
  let g := (lift (hp.trans hd)).prodMap (lift hp)
  let f := e.toAddMonoidHom.comp g
  refine ⟨S.H.subtype.comp f, ?_, fun z => (f z).property⟩
  apply Function.Injective.comp Subtype.val_injective
  apply Function.Injective.comp e.injective
  intro x y h
  exact Prod.ext (lift_injective (hp.trans hd) (congrArg Prod.fst h))
    (lift_injective hp (congrArg Prod.snd h))

assert_kernel_only lift_injective
assert_kernel_only distinct_zeros
assert_kernel_only paired_high
assert_kernel_only extra_height
assert_kernel_only augmented_high
assert_kernel_only even
assert_kernel_only odd
assert_kernel_only plane

end EmptySimplexMixed
