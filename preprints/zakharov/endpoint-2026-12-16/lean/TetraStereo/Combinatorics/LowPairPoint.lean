import TetraStereo.Combinatorics.SlotEleven

/-! # The parity of a point carried by exactly two peaks

For any other represented point of the same parity, the midpoint is
private to one of the two peaks. It cannot be shared because the shared
point is unique. The two private points are unique too, so at most two
other represented points have this parity.
-/
namespace Zakharov.Lattice
open Finset Family
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {x y z : Fin 5 → ℤ}

def NoPrivate (b : Fin 5 → Row (Fin n)) (c : Fin 5 → Fin 2) : Prop :=
  ∀ F x, Site b F x → parity x ≠ c

theorem Shared.distinct (hx : Shared b F G x) (hu : UnitConfig (fun i j => b j i)) (i : Fin n) :
    (fun j => b j i) ≠ x := by
  obtain ⟨_,rep,big,_⟩ := hx
  exact marker_distinct hu rep big i

namespace Shared
variable (hx : Shared b F G x) (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
  (hn : 124 ≤ n) (hf : Peak b F) (hg : Peak b G) (fg : F ≠ G)
include hx ho hu hn hf hg fg

theorem no_private : NoPrivate b (parity x) := by
  intro T y hy eq
  have copy := hx
  obtain ⟨A,rep,_,_,_,car⟩ := copy
  obtain ⟨_,uf,ug⟩ := shared_counts ho hu hn hf hg fg hx
  have split := car T hy.peak (hy.parity_subset rep eq)
  have uniq : ∃! w, Site b T w := by rcases split with rfl|rfl <;> assumption
  have ne : y ≠ x := by
    intro e
    subst y
    rcases split with rfl|rfl
    · exact hx.not_private hg fg hy
    exact hx.symm.not_private hf fg.symm hy
  obtain ⟨_,hz,nz,_⟩ := hy.midpoint rep ne eq
  exact nz (uniq.unique hz hy)

theorem private_middle (hy : Represents b B y) (ne : y ≠ x) (eq : parity y = parity x) :
    ∃ z, (∀ l, x l + y l = z l + z l) ∧ (Site b F z ∨ Site b G z) := by
  have copy := hx
  obtain ⟨A,rep,_,_,_,car⟩ := copy
  obtain ⟨z,mid,hz,big⟩ := parity_midpoint rep hy ne.symm eq.symm
  have nx : z ≠ x := by
    rintro rfl
    exact ne (funext fun l => by have := mid l; omega)
  have bound (T) (ht : Peak b T) (sub : A ∪ B ⊆ T) : T = F ∨ T = G :=
    car T ht (subset_union_left.trans sub)
  refine ⟨z,mid,?_⟩
  by_cases inc : A ∪ B ⊆ F
  · have pair : Paired b F G z := ⟨A ∪ B,hz,big,inc,bound⟩
    exact .inl ((pair.cases hf).resolve_right fun other =>
      nx (shared_unique ho hu hn hf hg fg hx other))
  exact .inr ⟨hg,A ∪ B,hz,big,fun T ht sub =>
    (bound T ht sub).resolve_left (fun e => inc (e ▸ sub))⟩

theorem parity_cap (S : Finset (Fin 5 → ℤ))
    (rep : ∀ y ∈ S, ∃ B, Represents b B y)
    (ne : ∀ y ∈ S, y ≠ x) (same : ∀ y ∈ S, parity y = parity x) : S.card ≤ 2 := by
  obtain ⟨_,⟨r,_,ur⟩,⟨s,_,us⟩⟩ := shared_counts ho hu hn hf hg fg hx
  let reflect (z : Fin 5 → ℤ) (l : Fin 5) := z l + z l - x l
  have sub : S ⊆ {reflect r,reflect s} := by
    intro y hy
    obtain ⟨B,hB⟩ := rep y hy
    obtain ⟨z,mid,which⟩ := hx.private_middle ho hu hn hf hg fg hB (ne y hy) (same y hy)
    have e : y = reflect z := by
      funext l
      unfold reflect
      have := mid l
      omega
    rw [e,mem_insert,mem_singleton]
    exact which.imp (fun a => congrArg reflect (ur z a)) (fun a => congrArg reflect (us z a))
  exact (card_le_card sub).trans (card_insert_le _ _ |>.trans (by simp))

end Shared
assert_kernel_only Shared.no_private
assert_kernel_only Shared.private_middle
assert_kernel_only Shared.parity_cap
#print axioms Zakharov.Lattice.Shared.parity_cap
end Zakharov.Lattice
