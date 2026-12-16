import TetraStereo.Combinatorics.LeapFeedbackContrast
import TetraStereo.Combinatorics.UniversalRecoverDistance

/-! # Adaptive identification costs the second largest prime period

All mixed blocks are allowed. Site indices are registered, the initial
read counts, and the upper bound uses no repeated site on a path.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive.Feedback

open Tree Finset

variable {n p q r j : ℕ} {S : Finset ℕ} {x : ℕ → Bool}

/-- Covers every hidden word and every path with at most e adversarial substitutions. -/
def Registered (n : ℕ) (S : Finset ℕ) (t : Tree) (e : ℕ) :=
  ∀ r ∈ S, ∀ x : ℕ → Bool, PrimeWord n r x →
    ∀ k a, Path x t k a → k ≤ e → a = r

def costs (n : ℕ) (S : Finset ℕ) (e : ℕ) :=
  {d | ∃ t, legal n [] t = true ∧ Registered n S t e ∧ depth t = d}

theorem block_member {v : List Bool} (hv : v.length = r) {c : Bool} (h : c ∈ v) :
    ∃ i < r, signal r v i = c := by
  obtain ⟨i,hi,a⟩ := List.mem_iff_getElem.mp h
  have l : i < r := hi.trans_eq hv
  refine ⟨i,l,?_⟩
  rw [signal,Nat.mod_eq_of_lt l,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact a

theorem mixed_block {v : List Bool} (hv : v.length = r) (ht : true ∈ v) (hf : false ∈ v) :
    Word r (signal r v) := by
  obtain ⟨i,hi,one⟩ := block_member hv ht
  obtain ⟨j,hj,zero⟩ := block_member hv hf
  refine ⟨fun i => by simp [signal],card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,one⟩⟩,?_⟩
  have sub : (range r).filter (fun k => signal r v k = true) ⊂ range r := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    have no := (mem_filter.mp (h (mem_range.mpr hj))).2
    rw [zero] at no
    contradiction
  simpa [weight] using card_lt_card sub

theorem registered_correct {t : Tree} {e : ℕ} (sub : S ⊆ n.primeFactors)
    (h : Registered n S t e) (hr : r ∈ S) : CorrectFor t e r := by
  intro v hv ht hf
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (sub hr)
  exact h r hr _ ⟨pr,dv,mixed_block hv ht hf⟩

/-- Even unrestricted repeated-site strategies satisfy this lower bound. -/
theorem lower (h : TopTwo n S p q) {t : Tree} {e : ℕ} (ok : Registered n S t e) :
    p*(e+1) ≤ depth t :=
  tree_lower h.first.one_lt h.lt (registered_correct h.sub ok h.left)
    (registered_correct h.sub ok h.right)

theorem upper (h : TopTwo n S p q) :
    ∃ t, legal n [] t = true ∧ Registered n S t 0 ∧ depth t = p := by
  obtain ⟨t,l,d,a⟩ := sweep h
  have ok : Registered n S t 0 := by
    intro r hr x w k v path le
    exact (path_readout path le).symm.trans (a r hr x w.2.2)
  exact ⟨t,l,ok,le_antisymm d (by simpa using lower h ok)⟩

theorem least_clean (h : TopTwo n S p q) : IsLeast (costs n S 0) p := by
  refine ⟨upper h,?_⟩
  rintro _ ⟨t,_,ok,rfl⟩
  simpa using lower h ok

theorem top_two (sub : S ⊆ n.primeFactors) (size : 2 ≤ S.card) :
    ∃ p q, TopTwo n S p q := by
  obtain ⟨q,hq,maxq⟩ := S.exists_max_image id (card_pos.mp (by omega))
  have large : 0 < (S.erase q).card := by rw [card_erase_of_mem hq];omega
  obtain ⟨p,hp,maxp⟩ := (S.erase q).exists_max_image id (card_pos.mp large)
  obtain ⟨ne,mem⟩ := mem_erase.mp hp
  exact ⟨p,q,sub,mem,hq,lt_of_le_of_ne (maxq p mem) ne,
    fun r hr nr => maxp r (mem_erase.mpr ⟨nr,hr⟩)⟩

theorem finite_family (sub : S ⊆ n.primeFactors) (size : 2 ≤ S.card) :
    ∃ p q, TopTwo n S p q ∧ IsLeast (costs n S 0) p := by
  obtain ⟨p,q,h⟩ := top_two sub size
  exact ⟨p,q,h,least_clean h⟩

theorem all_primes (size : 2 ≤ n.primeFactors.card) :
    ∃ p q, TopTwo n n.primeFactors p q ∧ IsLeast (costs n n.primeFactors 0) p :=
  finite_family (Subset.refl _) size

assert_kernel_only mixed_block
assert_kernel_only registered_correct
assert_kernel_only programmable
assert_kernel_only binary_probe
assert_kernel_only contrast_tree
assert_kernel_only contrast_iff
assert_kernel_only prefix_iff
assert_kernel_only prefix_depth_iff
assert_kernel_only lower
assert_kernel_only upper
assert_kernel_only least_clean
assert_kernel_only top_two
assert_kernel_only finite_family
assert_kernel_only all_primes

end TetraStereo.Combinatorics.Universal.Recover.Adaptive.Feedback
