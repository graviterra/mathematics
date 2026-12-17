import TetraStereo.Combinatorics.UniversalMolOrbitRadicalParity

/-! # The degree from measured products

For the nonzero generators, each subset whose product lies in the base
field supplies one parity check. Counting *all* such subsets gives the
degree without choosing a basis. A sum over the automorphism group can
be evaluated by expanding first or by using the sign of each summand.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.OrbitRadical
noncomputable section

variable {ι : Type} (K : Subfield ℝ) (r : ι → ℝ)

def word (T : Finset ι) (g : Aut K r) : ℝ := ∏ i ∈ T, flip K r g i

def checks (S : Finset ι) : Finset (Finset ι) := by
  classical
  exact S.powerset.filter fun T => (∏ i ∈ T, r i) ∈ K

theorem word_mul (sq : ∀ i, r i ^ 2 ∈ K) (T : Finset ι) (g h : Aut K r) :
    word K r T (g*h) = word K r T g * word K r T h := by
  simp only [word,flip_mul K r sq,Finset.prod_mul_distrib]

theorem word_sq (sq : ∀ i, r i ^ 2 ∈ K) (T : Finset ι) (g : Aut K r) :
    word K r T g ^ 2 = 1 := by
  rw [word,← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by
    rcases flip_eq K r sq g i with e|e <;> rw [e] <;> norm_num

theorem word_sign (sq : ∀ i, r i ^ 2 ∈ K) (T : Finset ι) (g : Aut K r) :
    word K r T g = 1 ∨ word K r T g = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [word_sq K r sq,one_pow])

theorem cancel_character [Fintype (Aut K r)] (χ : Aut K r → ℝ)
    (mul : ∀ a g, χ (a*g) = χ a * χ g) (ne : ¬ ∀ g, χ g = 1) :
    ∑ g, χ g = 0 := by
  obtain ⟨a,ha⟩ := not_forall.mp ne
  have e : χ a * ∑ g, χ g = ∑ g, χ g := by
    rw [Finset.mul_sum]
    exact Fintype.sum_bijective (a * ·) (Group.mulLeft_bijective a) _ _
      (fun g => (mul a g).symm)
  have z : (χ a - 1) * ∑ g, χ g = 0 := by rw [sub_mul,e,one_mul,sub_self]
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ha)

def weight (S : Finset ι) (g : Aut K r) := ∏ i ∈ S, (1 + flip K r g i)

theorem weight_eq (sq : ∀ i, r i ^ 2 ∈ K) (S : Finset ι) (g : Aut K r) :
    weight K r S g = if ∀ i ∈ S, flip K r g i = 1 then (2:ℝ)^S.card else 0 := by
  unfold weight
  split
  · rename_i ok
    rw [Finset.prod_congr (s₂ := S) (g := fun _ => (2:ℝ)) rfl
      (fun i hi => by rw [ok i hi]; norm_num),Finset.prod_const]
  rename_i bad
  push Not at bad
  obtain ⟨i,hi,fail⟩ := bad
  exact Finset.prod_eq_zero hi (by rw [(flip_eq K r sq g i).resolve_left fail]; norm_num)

theorem weight_sum [Finite ι] [Fintype (Aut K r)] (sq : ∀ i, r i ^ 2 ∈ K)
    (S : Finset ι) (nz : ∀ i ∈ S, r i ≠ 0) :
    ∑ g : Aut K r, weight K r S g =
      ((checks K r S).card : ℝ) * Module.finrank K (extension K r) := by
  classical
  simp only [weight,Finset.prod_one_add]
  rw [Finset.sum_comm]
  have eq : ∑ T ∈ checks K r S, (Module.finrank K (extension K r) : ℝ) =
      ((checks K r S).card : ℝ) * Module.finrank K (extension K r) := by simp
  rw [← eq,checks,Finset.sum_filter]
  refine Finset.sum_congr rfl fun T hT => ?_
  have sub := Finset.mem_powerset.mp hT
  have nzT := fun i hi => nz i (sub hi)
  split
  · rename_i known
    have h := (parity_iff K r sq T nzT).mp known
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    rw [← Nat.card_eq_fintype_card,aut_count K r sq]
  rename_i missing
  exact cancel_character K r (word K r T) (word_mul K r sq T)
    (fun h => missing ((parity_iff K r sq T nzT).mpr h))

/-- The number of real embeddings times the number of parity checks is
the size of the Boolean cube on the nonzero generators. -/
theorem degree [Finite ι] (sq : ∀ i, r i ^ 2 ∈ K) (S : Finset ι)
    (support : ∀ i, i ∈ S ↔ r i ≠ 0) :
    Module.finrank K (extension K r) * (checks K r S).card = 2 ^ S.card := by
  classical
  letI := finite K r sq
  letI := Fintype.ofFinite (Aut K r)
  have eq (g : Aut K r) : weight K r S g = if g = 1 then (2:ℝ)^S.card else 0 := by
    rw [weight_eq K r sq]
    refine if_congr ?_ rfl rfl
    constructor
    · intro ok
      apply flip_injective K r sq
      funext i
      by_cases z : r i = 0
      · rw [flip_zero K r sq g i z,flip_one K r sq]
      rw [ok i ((support i).mpr z),flip_one K r sq]
    rintro rfl i _
    exact flip_one K r sq i
  have total := weight_sum K r sq S (fun i => (support i).mp)
  simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,if_true] at total
  rw [Nat.mul_comm]
  exact_mod_cast total.symm

assert_kernel_only word_mul
assert_kernel_only word_sq
assert_kernel_only word_sign
assert_kernel_only cancel_character
assert_kernel_only weight_eq
assert_kernel_only weight_sum
assert_kernel_only degree
end
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.OrbitRadical
