import TetraStereo.Combinatorics.ShortBuild
import TetraStereo.Combinatorics.ShortFinite
import TetraStereo.Combinatorics.ShortScaling
import TetraStereo.Combinatorics.EdelOdd
import TetraStereo.Combinatorics.MomentFive

/-!
# The finite family of size tests in dimension five

The size sets are initial intervals. Between 2 and 126, membership is
equivalent to realizing a tree on a single configuration over the relevant
field. This reduces comparison of the maxima to the sizes 43 through 126.
Once the lattice maximum is known, at most two adjacent size tests suffice.
-/

namespace Zakharov.Short

variable {m d p : ℕ}

/-- Every restriction of an attained lattice configuration is admissible. -/
theorem lSizes_iff : m ∈ lSizes d ↔ m ≤ L d := by
  refine ⟨fun h => le_csSup (lBounded d) h, fun h => ?_⟩
  obtain ⟨X,hX⟩ := lAttained d
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin (L d)) by simpa)
  exact ⟨_,unit_reindex hX f⟩

/-- Every restriction of an attained prime-field configuration is admissible. -/
theorem wSizes_iff (hp : p.Prime) : m ∈ wSizes p d ↔ m ≤ weak p d :=
  ⟨fun h => le_csSup (wBounded hp d) h, fun h => restrict_size h (weakAttained hp d)⟩

/-- One common choice of points must fit the entire tree. -/
def realizable (K : Type) [Field K] (m : ℕ) : Prop :=
  ∃ T : Tree 126 5 (Fin m), ∃ X : Fin m → Fin 5 → K, T.fits X

/-- The same finite list serves for every field. -/
theorem realizable_list (m : ℕ) :
    ∃ ts : List (Tree 126 5 (Fin m)), ts.Nodup ∧
      ∀ (K : Type) [Field K], realizable K m ↔
        ∃ T ∈ ts, ∃ X : Fin m → Fin 5 → K, T.fits X := by
  obtain ⟨ts,hnd,hall⟩ := Tree.list_exists 126 5 (Fin m)
  exact ⟨ts,hnd,fun _ _ => ⟨fun ⟨T,h⟩ => ⟨T,hall T,h⟩,fun ⟨T,_,h⟩ => ⟨T,h⟩⟩⟩

/-- Clear the denominators of a rational realization simultaneously at all nodes. -/
theorem lSizes_tree (hm : 2 ≤ m) (hm' : m ≤ 126) :
    m ∈ lSizes 5 ↔ realizable ℚ m := by
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨T,hT⟩ := rational_tree hA (show Fintype.card (Fin m) ≤ 126 by simpa)
    exact ⟨T,_,hT⟩
  · rintro ⟨T,X,hX⟩
    obtain ⟨A,_,hA⟩ := T.integer X hX
    exact ⟨A,hA⟩

theorem wSizes_tree [Fact p.Prime] (hp : cost 126 6 < p) (hm : 2 ≤ m) (hm' : m ≤ 126) :
    m ∈ wSizes p 5 ↔ realizable (ZMod p) m := by
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hc : Fintype.card (Fin m) ≤ 126 := by simpa
  constructor
  · rintro ⟨X,hX⟩
    obtain ⟨T,hT⟩ := (prime_iff X hc hp).mp hX
    exact ⟨T,X,hT⟩
  · rintro ⟨T,X,hX⟩
    exact ⟨X,(prime_iff X hc hp).mpr ⟨T,hX⟩⟩

private theorem interval {a b : ℕ} (ha : 42 ≤ a) (hb : 42 ≤ b)
    (ha' : a ≤ 126) (hb' : b ≤ 126) :
    a = b ↔ ∀ m : ℕ, 43 ≤ m → m ≤ 126 → (m ≤ a ↔ m ≤ b) := by
  refine ⟨by rintro rfl; simp, fun h => le_antisymm ?_ ?_⟩
  · by_cases hlo : 43 ≤ a
    · exact (h a hlo ha').mp le_rfl
    · omega
  · by_cases hlo : 43 ≤ b
    · exact (h b hlo hb').mpr le_rfl
    · omega

/-- Equality of maxima is exactly agreement on the 84 unresolved sizes. -/
theorem weak_eq_iff [Fact p.Prime] (hp : cost 126 6 < p) :
    weak p 5 = L 5 ↔ ∀ m : ℕ, 43 ≤ m → m ≤ 126 →
      (realizable (ZMod p) m ↔ realizable ℚ m) := by
  have pr := (Fact.out : p.Prime)
  have h3 : 3 ≤ p := Nat.succ_le_of_lt <| lt_of_le_of_lt
    ((show 2 ≤ cost 126 1 by decide +kernel).trans
      (cost_mono (by decide : 0 < 126) (by decide : 1 ≤ 6))) hp
  rw [interval ((Edel.Modular.prime_bound pr).mpr h3) edel
    (MomentFive.weak_bound_five pr) MomentFive.lattice_bound_five]
  refine forall_congr' fun m => forall_congr' fun hm => forall_congr' fun hm' => ?_
  have h2 := le_trans (by decide : 2 ≤ 43) hm
  rw [← wSizes_tree hp h2 hm', ← lSizes_tree h2 hm', wSizes_iff pr, lSizes_iff]

/-- Only the lattice endpoint and its successor matter once that endpoint is known. -/
theorem weak_eq_boundary_iff [Fact p.Prime] (hp : cost 126 6 < p) :
    weak p 5 = L 5 ↔ realizable (ZMod p) (L 5) ∧
      (L 5 < 126 → ¬ realizable (ZMod p) (L 5 + 1)) := by
  have pr := (Fact.out : p.Prime)
  have h2 : 2 ≤ L 5 := le_trans (by decide : 2 ≤ 42) edel
  have upper := MomentFive.lattice_bound_five
  have next (h : L 5 < 126) :
      realizable (ZMod p) (L 5 + 1) ↔ L 5 + 1 ≤ weak p 5 :=
    (wSizes_tree hp (Nat.le_succ_of_le h2) h).symm.trans (wSizes_iff pr)
  rw [← wSizes_tree hp h2 upper, wSizes_iff pr]
  constructor
  · intro he
    exact ⟨he.ge,fun h hr => (Nat.lt_irrefl _ (he ▸ (next h).mp hr : L 5 < L 5))⟩
  · rintro ⟨hl,hn⟩
    refine le_antisymm (le_of_not_gt fun h => ?_) hl
    have h' := h.trans_le (MomentFive.weak_bound_five pr)
    exact hn h' ((next h').mpr h)

assert_kernel_only lSizes_iff
assert_kernel_only wSizes_iff
assert_kernel_only realizable_list
assert_kernel_only lSizes_tree
assert_kernel_only wSizes_tree
assert_kernel_only weak_eq_iff
assert_kernel_only weak_eq_boundary_iff
#print axioms Zakharov.Short.weak_eq_iff
#print axioms Zakharov.Short.weak_eq_boundary_iff

end Zakharov.Short
