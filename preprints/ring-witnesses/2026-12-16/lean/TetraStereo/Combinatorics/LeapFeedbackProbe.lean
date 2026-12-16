import TetraStereo.Combinatorics.LeapFeedbackTree
import TetraStereo.Combinatorics.UniversalRecoverDistanceCore
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic

/-! # Programming a registered site by the Chinese remainder theorem -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive.Feedback

open Tree Finset

variable {n p q r j : ℕ} {S : Finset ℕ} {x : ℕ → Bool}

open scoped Function

/-- The site is selected before the actual period and signal are supplied.
Each candidate period may specify its own reference site. -/
theorem programmable (hn : 0 < n) (sub : S ⊆ n.primeFactors) (f : ℕ → ℕ) :
    ∃ i < n, ∀ r ∈ S, i % r = f r % r ∧
      ∀ x : ℕ → Bool, Word r x → x i = x (f r) := by
  have nz : ∀ r ∈ S, id r ≠ 0 :=
    fun _ h => (Nat.prime_of_mem_primeFactors (sub h)).ne_zero
  have cop : Set.Pairwise (S : Set ℕ) (Nat.Coprime on (id : ℕ → ℕ)) :=
    fun _ h _ k ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (sub h))
      (Nat.prime_of_mem_primeFactors (sub k))).mpr ne
  let u := Nat.chineseRemainderOfFinset f id S nz cop
  refine ⟨u.val % n,Nat.mod_lt _ hn,fun r hr => ?_⟩
  have dv := Nat.dvd_of_mem_primeFactors (sub hr)
  have eq : u.val % n % r = f r % r :=
    (Nat.mod_mod_of_dvd u.val dv).trans (u.property r hr)
  exact ⟨eq,fun x h => (h.1 _).trans ((congrArg x eq).trans (h.1 _).symm)⟩

/-- With two different known readings, one query can ask any binary
question about the latent period. -/
theorem binary_probe (hn : 0 < n) (sub : S ⊆ n.primeFactors)
    (u v : ℕ) (yes : Finset ℕ) :
    ∃ i < n, ∀ r ∈ S, ∀ x : ℕ → Bool, Word r x → x u ≠ x v →
      (x i = x v ↔ r ∈ yes) ∧ (x i = x u ↔ r ∉ yes) := by
  obtain ⟨i,hi,e⟩ := programmable hn sub (fun r => if r ∈ yes then v else u)
  refine ⟨i,hi,fun r hr x h ne => ?_⟩
  rw [(e r hr).2 x h]
  by_cases a : r ∈ yes <;> simp [a,ne,Ne.symm ne]

/-- The known reference bit and the fact of a contrast are side
information. The two reference reads are excluded from the depth here. -/
def Separates (S : Finset ℕ) (u v : ℕ) (c : Bool) (t : Tree) : Prop :=
  ∀ r ∈ S, ∀ x : ℕ → Bool, Word r x → x u = c → x v ≠ c → readout x t = r

/-- Split the current candidates into two groups, each fitting the remaining budget. -/
theorem split_candidates {m : ℕ} (size : S.card ≤ m*2) :
    ∃ T ⊆ S, T.card ≤ m ∧ (S \ T).card ≤ m := by
  by_cases small : S.card ≤ m
  · exact ⟨S,Subset.refl _,small,by simp⟩
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq (show m ≤ S.card by omega)
  refine ⟨T,sub,eq.le,?_⟩
  rw [card_sdiff_of_subset sub,eq]
  omega

theorem after_contrast (hn : 0 < n) (sub : S ⊆ n.primeFactors)
    (u v : ℕ) (c : Bool) {k : ℕ} (size : S.card ≤ 2^k) :
    ∃ t, InRange n t ∧ depth t ≤ k ∧ Separates S u v c t := by
  induction k generalizing S with
  | zero =>
    rcases S.eq_empty_or_nonempty with e|⟨s,hs⟩
    · exact ⟨leaf 0,trivial,le_rfl,by simp [Separates,e]⟩
    exact ⟨leaf s,trivial,le_rfl,fun r hr _ _ _ _ => card_le_one.mp size s hs r hr⟩
  | succ k ih =>
    rw [pow_succ] at size
    obtain ⟨T,st,l,h⟩ := split_candidates size
    obtain ⟨a,ra,da,ca⟩ := ih ((sdiff_subset : S \ T ⊆ S).trans sub) h
    obtain ⟨b,rb,db,cb⟩ := ih (st.trans sub) l
    obtain ⟨i,hi,probe⟩ := binary_probe hn sub u v T
    refine ⟨compareAt i c a b,compare_range hi c ra rb,by rw [compare_depth];omega,?_⟩
    intro r hr x w eq ne
    have z := (probe r hr x w (by rw [eq];exact Ne.symm ne)).2
    rw [eq] at z
    rw [compare_read]
    by_cases same : x i = c
    · rw [if_pos same]
      exact ca r (mem_sdiff.mpr ⟨hr,z.mp same⟩) x w eq ne
    rw [if_neg same]
    exact cb r (by by_contra no; exact same (z.mpr no)) x w eq ne

theorem contrast_tree (hn : 0 < n) (sub : S ⊆ n.primeFactors)
    (u v : ℕ) (c : Bool) {k : ℕ} (size : S.card ≤ 2^k) :
    ∃ t, legal n [] t = true ∧ depth t ≤ k ∧ Separates S u v c t := by
  obtain ⟨t,a,d,e⟩ := after_contrast hn sub u v c size
  obtain ⟨t',l,d',eq⟩ := prune a
  exact ⟨t',l,d'.trans d,fun r h x w hx hy => (eq x).trans (e r h x w hx hy)⟩

assert_kernel_only programmable
assert_kernel_only binary_probe
assert_kernel_only split_candidates
assert_kernel_only after_contrast
assert_kernel_only contrast_tree

end TetraStereo.Combinatorics.Universal.Recover.Adaptive.Feedback
