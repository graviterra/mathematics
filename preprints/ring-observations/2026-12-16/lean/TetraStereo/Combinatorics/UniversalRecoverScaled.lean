import TetraStereo.Combinatorics.UniversalRecoverScaledUpper
import TetraStereo.Combinatorics.UniversalRecoverScaledLower
import TetraStereo.Combinatorics.UniversalRecoverCriticalSchedule
import TetraStereo.Combinatorics.UniversalRecoverCollisionFull
import TetraStereo.Combinatorics.UniversalRecoverTwelve

/-!
# Sharp period identification from four observations

For every positive multiplier m, a permitted fourth time exists.
The lower bound holds unconditionally. The matching upper bound uses
the stated three-square hypothesis. At length 1470 the two directions,
even for the complete pooled record, need no extra assumption.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Scaled
open Critical Collision

variable {m t e n : ℕ} [NeZero m] [NeZero n]

/-- A decoder exists because all explanations of a given reading agree on
the same label. The definition makes no claim about runtime. -/
theorem lower (time : Schedule (210*m) t) (small : e ≤ radius m) :
    Decodable (210*m) t e := by
  classical
  let Candidate := fun (b : ℕ × ℕ × ℕ × ℕ) (p : ℕ) =>
    ∃ (a : ℕ → Bool) (w : ZMod (210*m) → Bool), label p ∧ PrimeWord (210*m) p a ∧
      Close a w e ∧ readings w t = b
  let F := fun b => if h : ∃ p, Candidate b p then h.choose else 0
  refine ⟨F,?_⟩
  intro p a w hp hx cx
  have h : ∃ q, Candidate (readings w t) q := ⟨p,a,w,hp,hx,cx,rfl⟩
  rw [show F (readings w t) = h.choose by simp only [F,dif_pos h]]
  obtain ⟨b,v,hq,hy,cy,eq⟩ := h.choose_spec
  exact unique time small hq hp hy hx cy cx eq

theorem exact_radius (leg : ThreeSquares) (time : Schedule (210*m) t) :
    Decodable (210*m) t e ↔ e ≤ radius m :=
  ⟨upper leg time,lower time⟩

theorem all_sizes (leg : ThreeSquares) (m : ℕ) [NeZero m] :
    ∃ t : ℕ, 0 < t ∧ t < 210*m ∧ Schedule (210*m) t ∧
      ∀ e, Decodable (210*m) t e ↔ e ≤ radius m := by
  obtain ⟨t,ht,le,h⟩ := schedule_exists m
  exact ⟨t,ht,le,h,fun _ => exact_radius leg h⟩

/-- The observer receives every pooled count, at arbitrary nonnegative integer times. -/
def FullDecodable (n e : ℕ) [NeZero n] : Prop :=
  ∃ F : (ℕ → ℕ) → ℕ, ∀ p a (w : ZMod n → Bool),
    label p → PrimeWord n p a → Close a w e → F (traffic w) = p

theorem full_of_four (h : Decodable n t e) : FullDecodable n e := by
  obtain ⟨F,f⟩ := h
  exact ⟨fun b => F (b 1,b 2,b 3,b t),f⟩

theorem full_lower (small : e ≤ radius m) : FullDecodable (210*m) e := by
  obtain ⟨_,_,_,h⟩ := schedule_exists m
  exact full_of_four (lower h small)

/-- Every multiple of 490 retains the entire-record obstruction, with
68 changes per block. -/
theorem full_upper {k : ℕ} (size : n = k*490) (h : FullDecodable n e) : e < k*68 := by
  obtain ⟨F,f⟩ := h
  by_contra! high
  apply Full.impossible Full.twelve size
  refine ⟨F,?_⟩
  intro p w hp hsrc close
  apply f p (pulse p) w _ hsrc (le_trans close high)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  unfold label
  omega

theorem full_1470 (e : ℕ) : FullDecodable 1470 e ↔ e ≤ 203 := by
  constructor
  · intro h
    have := full_upper (show 1470 = 3*490 by decide) h
    omega
  intro he
  apply full_lower (m := 7)
  apply he.trans
  apply Nat.le_floor
  norm_num
  linarith only [threshold.1]

theorem four_1470 (time : Schedule 1470 t) (e : ℕ) :
    Decodable 1470 t e ↔ e ≤ 203 := by
  refine ⟨fun h => (full_1470 e).mp (full_of_four h),fun he => ?_⟩
  apply lower (m := 7) time
  apply he.trans
  apply Nat.le_floor
  norm_num
  linarith only [threshold.1]

assert_kernel_only lower
assert_kernel_only exact_radius
assert_kernel_only all_sizes
assert_kernel_only full_of_four
assert_kernel_only full_lower
assert_kernel_only full_upper
assert_kernel_only full_1470
assert_kernel_only four_1470
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Scaled
