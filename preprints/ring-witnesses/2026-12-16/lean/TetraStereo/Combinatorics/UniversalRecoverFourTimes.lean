import TetraStereo.Combinatorics.UniversalRecoverMoments

/-!
# Four pooled counts recover the minority size and its residue moments at 210

Only times 1, 2, 3 and 5 are read. Spread at time 4 duplicates that at 2,
because multiplication by 107 permutes all 210 displacements.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic

/-- The smaller color class, obtained by completing the square. -/
def total (b : ℕ → ℕ) : ℕ := 105 - Nat.sqrt (105^2 - b 1 / 2)

theorem total_eq (w : ZMod 210 → Bool) (hw : upCount w ≤ 105) :
    total (traffic w) = upCount w := by
  have sq : (105-upCount w)^2 + upCount w * (210-upCount w) = 105^2 := by
    conv_rhs => rw [show 105 = 105-upCount w+upCount w by omega]
    rw [show 210-upCount w = 2*(105-upCount w)+upCount w by omega]
    ring
  rw [total,count_pairs,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.sub_eq_of_eq_add sq.symm,Nat.sqrt_eq',Nat.sub_sub_self hw]

theorem spread_four (w : ZMod 210 → Bool) : spread w 4 = spread w 2 := by
  let perm : ZMod 210 ≃ ZMod 210 := {
    toFun := (107 * ·)
    invFun := (53 * ·)
    left_inv := fun d => by
      dsimp only
      rw [← mul_assoc,show (53 : ZMod 210)*107 = 1 by decide,one_mul]
    right_inv := fun d => by
      dsimp only
      rw [← mul_assoc,show (107 : ZMod 210)*53 = 1 by decide,one_mul]
  }
  unfold spread
  refine Fintype.sum_equiv perm _ _ (fun d => ?_)
  have e : ((2 : ℕ) : ZMod 210) * perm d = ((4 : ℕ) : ZMod 210) * d := by
    change ((2 : ℕ) : ZMod 210) * (107*d) = _
    rw [← mul_assoc,show ((2 : ℕ) : ZMod 210) * 107 = ((4 : ℕ) : ZMod 210) by decide]
  rw [e]

private def fourSpread (b : ℕ → ℕ) (p : ℕ) :=
  if p = 2 then 2*b 2
  else if p = 3 then 2*b 3 + 2*b 2 - b 1
  else if p = 5 then 2*b 5 + 2*b 2 - b 1
  else 0

private theorem fourSpread_eq (w : ZMod 210 → Bool) (p : ℕ)
    (hp : p ∈ ([2,3,5] : List ℕ)) :
    fourSpread (traffic w) p = spread w p := by
  have a : 2*traffic w 2 = spread w 2 := by
    have h : 2*traffic w 2 + spread w 1 = spread w 1 + spread w 2 := balance w 1
    omega
  have c : 2*traffic w 3 + spread w 2 = spread w 1 + spread w 3 := balance w 2
  have d : 2*traffic w 5 + spread w 4 = spread w 1 + spread w 5 := balance w 4
  rw [spread_four] at d
  simp at hp
  rcases hp with rfl|rfl|rfl <;> simp [fourSpread,traffic_one,a,c,d]

/-- Recover the sum of squared up counts modulo p for p = 2, 3 or 5
when up is a minority color. -/
def seen (b : ℕ → ℕ) (p : ℕ) : ℕ :=
  (2*p*((210/p)*total b) - fourSpread b p)/(2*p)

theorem seen_eq (w : ZMod 210 → Bool) (hw : upCount w ≤ 105)
    (p : ℕ) (hp : p ∈ ([2,3,5] : List ℕ)) : seen (traffic w) p = mom w p := by
  have div := (show ∀ i ∈ ([2,3,5] : List ℕ), i ∣ 210 by decide) p hp
  have pos := Nat.pos_of_dvd_of_pos div (by decide)
  rw [seen,total_eq w hw,fourSpread_eq w p hp,← spread_mom w div,
    Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]

theorem four_congr {b c : ℕ → ℕ} (h1 : b 1 = c 1) (h2 : b 2 = c 2)
    (h3 : b 3 = c 3) (h5 : b 5 = c 5) : total b = total c ∧ seen b = seen c := by
  have t : total b = total c := by rw [total,total,h1]
  refine ⟨t,?_⟩
  funext p
  simp only [seen,t,fourSpread,h1,h2,h3,h5]

assert_kernel_only total_eq
assert_kernel_only spread_four
assert_kernel_only seen_eq
assert_kernel_only four_congr
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
