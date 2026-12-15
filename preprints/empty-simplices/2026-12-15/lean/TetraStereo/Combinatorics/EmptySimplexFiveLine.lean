import TetraStereo.Combinatorics.EmptySimplexRigidityTriples

/-!
# The exceptional affine line at the prime five

The two coordinates of the signed count vector are recovered by the
matrix [[3,1],[1,-3]] up to scale. Their absolute sum controls how many
unpaired entries a pair of saturated projections requires.
-/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
open scoped Classical

local instance instEmptySimplexFiveLinePrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {n : ℕ} {G : Fin n → Point 5}

private theorem atom_bound : ∀ x : ZMod 5,
    |3*swing (x*1) + swing (x*2)| + |swing (x*1) - 3*swing (x*2)| ≤ 10 := by
  decide +kernel

theorem five_norm (E : Finset (Fin n)) (f : Fin n → ZMod 5) :
    |3*groupSwing E f 1 + groupSwing E f 2| +
      |groupSwing E f 1 - 3*groupSwing E f 2| ≤ E.card * (10 : ℤ) := by
  unfold groupSwing
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)).trans
  rw [← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun i _ ↦ atom_bound (f i))

theorem five_not_both (hn : n = 15) (H : Tall G 6) (d : Dir 5)
    (hc : (bundle G d).card ≤ 1)
    (ho : 4 + (bundle G d).card ≤ (univ.filter (Opposite G)).card) :
    gap G d 1 ≠ 0 ∨ gap G d 2 ≠ 0 := by
  obtain ⟨E,he,hw⟩ := reduction hn H
  have l := five_norm E (fun i ↦ coord d (G i))
  rw [← hw d 1, ← hw d 2] at l
  by_contra! h
  let m := (5 : ℤ)*(3-(bundle G d).card)
  have hsq (a : ZMod 5) (h0 : gap G d a = 0) :
      balance G (row d a) = m ∨ balance G (row d a) = -m := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    unfold m
    rw [mul_pow]
    exact (sub_eq_zero.mp h0).symm
  rcases hsq 1 h.1 with h1|h1 <;> rcases hsq 2 h.2 with h2|h2 <;>
    rw [h1,h2,abs_eq_max_neg,abs_eq_max_neg] at l <;> unfold m at l <;> omega

private theorem extreme_point : ∀ x : ZMod 5, -3 ≤ swing x ∧ swing x ≤ 3 ∧
    (swing x = 3 → x = -1) ∧ (swing x = -3 → x = 1) := by decide +kernel

private theorem extreme_fiber (S : Finset (Dir 5)) (hf : S.card = 5) (f : Dir 5 → ZMod 5)
    {a : ZMod 5} (ha : a ≠ 0) (he : groupSwing S f a ^ 2 = (15 : ℤ)^2) :
    ∃ b : ZMod 5, b ≠ 0 ∧ ∀ i ∈ S, f i = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · have hle (i : Dir 5) (_ : i ∈ S) : swing (f i * a) ≤ 3 := (extreme_point _).2.1
    have eq : groupSwing S f a = ∑ _i ∈ S, (3 : ℤ) := by rw [h]; simp [hf]
    refine ⟨-1/a, div_ne_zero (by decide) ha, fun i hi ↦ ?_⟩
    exact (eq_div_iff ha).mpr ((extreme_point _).2.2.1 ((sum_eq_sum_iff_of_le hle).mp eq i hi))
  · have hle (i : Dir 5) (_ : i ∈ S) : (-3 : ℤ) ≤ swing (f i * a) := (extreme_point _).1
    have eq : (∑ _i ∈ S, (-3 : ℤ)) = groupSwing S f a := by rw [h]; simp [hf]
    refine ⟨1/a, div_ne_zero one_ne_zero ha, fun i hi ↦ ?_⟩
    exact (eq_div_iff ha).mpr ((extreme_point _).2.2.2
      ((sum_eq_sum_iff_of_le hle).mp eq i hi).symm)

/-- Every occupied direction consists of an opposite pair and its third
column. These third columns fill an entire affine line missing zero. -/
def Exceptional (G : Fin n → Point 5) : Prop :=
  (∀ i, G i ≠ 0) ∧ ∃ d : Dir 5, (bundle G d).card = 0 ∧
    (∀ e, e ≠ d → (bundle G e).card = 3 ∧ Opposite G e) ∧
    ∃ b : ZMod 5, b ≠ 0 ∧
      (triples G).image (residual G) = univ.filter (fun v ↦ coord d v = b)

private theorem line_size (d : Dir 5) (b : ZMod 5) :
    (univ.filter (fun v ↦ coord d v = b)).card = 5 := by
  have hs : ∀ d : Dir 5, ∀ b : ZMod 5,
      (univ.filter (fun v ↦ coord d v = b)).card = 5 := by decide +kernel
  exact hs d b

theorem exceptional_of_tight (hn : n = 15) (H : Tall G 6)
    {d : Dir 5} (hd : (bundle G d).card = 0)
    (hm : ∀ e, e ≠ d → (bundle G e).card = 3)
    (hp : ∀ e, (bundle G e).card = 3 → Opposite G e)
    {a : ZMod 5} (ha : a ≠ 0) (he : gap G d a = 0) : Exceptional G := by
  have hg := nonzero hn H
  have hm' (e : Dir 5) : (bundle G e).card = 0 ∨ (bundle G e).card = 2 ∨
      (bundle G e).card = 3 := by
    by_cases h : e = d
    · exact Or.inl (h.symm ▸ hd)
    exact Or.inr (Or.inr (hm e h))
  have hp' (e : Dir 5) (ht : (bundle G e).card = 2 ∨ (bundle G e).card = 3) :
      Opposite G e := by
    apply hp
    apply hm
    rintro rfl
    omega
  have ht : (triples G).card = 5 := by
    have he' : d ∈ emptyDirs G := mem_filter.mpr ⟨mem_univ _,hd⟩
    have hl := card_pos.mpr ⟨d,he'⟩
    have hc := triple_count hn hm'
    omega
  rw [gap, hd, balance_triples hm' hp'] at he
  have hs : groupSwing (triples G) (fun i ↦ coord d (residual G i)) a ^ 2 = (15 : ℤ)^2 := by
    exact (sub_eq_zero.mp he).symm
  obtain ⟨b,hb,hf⟩ := extreme_fiber _ ht _ ha hs
  refine ⟨hg,d,hd,fun e h ↦ ⟨hm e h,hp e (hm e h)⟩,b,hb,?_⟩
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,hf i hi⟩
  · rw [line_size,card_image_of_injOn (residual_inj hg hp),ht]

assert_kernel_only five_norm
assert_kernel_only five_not_both
assert_kernel_only exceptional_of_tight

end EmptySimplexRigidity
