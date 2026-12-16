import TetraStereo.Combinatorics.ShortLinkFive

/-!
# Adaptive comparison of exact size tests

The search is relative to a predicate. Counting queries does not
bound the work needed to evaluate a catalogue or an ideal.
-/
namespace Zakharov.Link
open Short
open scoped Classical

/-- Retain the largest successful size up to a ceiling, with a known
lower bound. At most one new size is inspected per level. -/
noncomputable def search (P : ℕ → Prop) (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 =>
    if a < b then
      let m := (a+b+1)/2
      if P m then search P m b k else search P a (m-1) k
    else a

theorem search_eq (P : ℕ → Prop) {a b x k : ℕ} (ha : a ≤ x) (hab : a ≤ b)
    (gap : b < a + 2^k) (test : ∀ i, a < i → i ≤ b → (P i ↔ i ≤ x)) :
    search P a b k = min b x := by
  induction k generalizing a b with
  | zero =>
    rw [search]
    rw [pow_zero] at gap
    omega
  | succ k ih =>
    rw [search]
    rw [pow_succ] at gap
    split
    · dsimp only
      split
      · next yes =>
        apply ih ((test _ (by omega) (by omega)).mp yes) (by omega) (by omega)
        exact fun i lo hi => test i (by omega) hi
      · next no =>
        have lt := mt (test ((a+b+1)/2) (by omega) (by omega)).mpr no
        rw [ih ha (by omega) (by omega) (fun i lo hi => test i lo (by omega))]
        omega
    · omega

theorem exact_lattice : search (fun i => obstruction i = 0) 42 126 7 = L 5 := by
  have hi := MomentFive.lattice_bound_five
  rw [search_eq _ edel (by decide) (by decide) (fun i lo h => obstruction_iff (by omega) h)]
  exact min_eq_right hi

variable {p : ℕ} [Fact p.Prime]

private theorem compare (hp : 2^1048576 < p) {a b k : ℕ}
    (ha : 42 ≤ a) (lo : a ≤ base) (hab : a ≤ b) (gap : b < a + 2^k)
    (cap : ∀ i, Possible i → i ≤ b) (hi : b ≤ 126 ∨ b ≤ a) :
    weak p 5 = L 5 ↔
      search (properAt p) a b k = search (fun i => obstruction i = 0) a b k := by
  have pr : p.Prime := Fact.out
  have large : Large p := ⟨pr.one_lt,fun q qr hd =>
    (((Nat.dvd_prime pr).mp hd).resolve_left qr.ne_one).symm ▸ hp⟩
  have hw : Answer (weak p 5) := .inr ⟨p,large,rfl⟩
  have hl : Answer (L 5) := .inl rfl
  have hw' := lo.trans hw.lower
  have hl' := lo.trans hl.lower
  have bound (i) (h : a < i) (h' : i ≤ b) : i ≤ 126 := by omega
  rw [search_eq _ hw' hab gap (fun i l u =>
    properAt_iff (Last.old_cut hp) (by omega) (bound i l u)),
    search_eq _ hl' hab gap (fun i l u => obstruction_iff (by omega) (bound i l u))]
  refine ⟨fun eq => by rw [eq],fun h => (five_tests hw hl).mpr ?_⟩
  intro i he
  have := cap i he
  omega

theorem four_rounds (hp : 2^1048576 < p) :
    weak p 5 = L 5 ↔ search (properAt p) 42 53 4 =
      search (fun i => obstruction i = 0) 42 53 4 :=
  compare hp le_rfl (le_max_left _ _) (by decide) (by decide)
    (fun _ h => h.2.2.1) (by omega)

def ceiling (a : ℕ) := max a (min 53 (a+5))

theorem three_rounds (hp : 2^1048576 < p) (a : ℕ) (he : a = max 42 (2 * weak p 4)) :
    weak p 5 = L 5 ↔ search (properAt p) a (ceiling a) 3 =
      search (fun i => obstruction i = 0) a (ceiling a) 3 := by
  rw [Last.four hp] at he
  change a = base at he
  subst a
  have hb : 42 ≤ base := le_max_left _ _
  apply compare hp hb le_rfl (le_max_left _ _) (by omega)
  · intro i h
    exact le_max_of_le_right (le_min h.2.2.1 h.2.1)
  · omega

assert_kernel_only search_eq
assert_kernel_only exact_lattice
assert_kernel_only four_rounds
assert_kernel_only three_rounds
#print axioms Zakharov.Link.three_rounds
end Zakharov.Link
