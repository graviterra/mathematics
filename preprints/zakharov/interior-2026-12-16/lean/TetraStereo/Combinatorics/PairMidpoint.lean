import TetraStereo.Combinatorics.PairSites

/-! # A midpoint remembers the carriers common to both endpoints

Endpoints may be vertices or additional integral points. Each representation
of the midpoint belongs to precisely the maximal supports common to the
two given representations. The endpoints need not be distinct for this
intersection property.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B Q : Finset (Fin n)}
  {x y q : Fin 5 → ℤ}

theorem midpoint_rep (ha : Represents b A x) (hb : Represents b B y)
    (eq : ∀ l, x l + y l = q l + q l) : Represents b (A ∪ B) q := by
  obtain ⟨θ,nt,mem,st,tx⟩ := ha
  obtain ⟨φ,nf,mf,sf,fy⟩ := hb
  refine ⟨fun i => (θ i + φ i) / 2,fun i => div_nonneg (add_nonneg (nt i) (nf i))
    (by norm_num),?_,?_,?_⟩
  · intro i
    rw [mem_union,mem,mf]
    have := nt i
    have := nf i
    constructor
    · rintro (h|h) <;> linarith
    · intro h
      by_cases t : 0 < θ i
      · exact Or.inl t
      · right; linarith
  · rw [←sum_div,sum_add_distrib,st,sf]
    norm_num
  · intro l
    have e : (x l : ℝ) + y l = (q l : ℝ) + q l := by exact_mod_cast eq l
    simp_rw [div_mul_eq_mul_div,add_mul]
    rw [←sum_div,sum_add_distrib,tx,fy,e]
    ring

private theorem at_singleton (ha : Represents b A x) {i : Fin n}
    (only : ∀ j ∈ A, j = i) : x = fun l => b l i := by
  obtain ⟨θ,nt,mem,st,tx⟩ := ha
  funext l
  have e : (x l : ℝ) = b l i := calc
    _ = ∑ j, θ j * (b l j : ℝ) := (tx l).symm
    _ = ∑ j, θ j * (b l i : ℝ) := by
      refine sum_congr rfl (fun j _ => ?_)
      by_cases hj : j ∈ A
      · rw [only j hj]
      rw [le_antisymm (le_of_not_gt (mt (mem j).mpr hj)) (nt j),zero_mul,zero_mul]
    _ = _ := by rw [←sum_mul,st,one_mul]
  exact_mod_cast e

theorem midpoint_support (ha : Represents b A x) (hb : Represents b B y)
    (ne : x ≠ y) (eq : ∀ l, x l + y l = q l + q l) :
    Represents b (A ∪ B) q ∧ 1 < (A ∪ B).card := by
  refine ⟨midpoint_rep ha hb eq,?_⟩
  by_contra! h
  obtain ⟨i,hi⟩ : A.Nonempty := by
    obtain ⟨θ,nt,mem,st,_⟩ := ha
    by_contra hA
    have z (j) : θ j = 0 := le_antisymm
      (le_of_not_gt (fun t => hA ⟨j,(mem j).mpr t⟩)) (nt j)
    simp [z] at st
  have only (j) (hj : j ∈ A ∪ B) : j = i :=
    card_le_one.mp h j hj i (mem_union_left _ hi)
  exact ne ((at_singleton ha (fun j hj => only j (mem_union_left _ hj))).trans
    (at_singleton hb (fun j hj => only j (mem_union_right _ hj))).symm)

theorem midpoint_carriers (ha : Represents b A x) (hb : Represents b B y)
    (hq : Represents b Q q) (hf : Peak b F) (eq : ∀ l, x l + y l = q l + q l) :
    Q ⊆ F ↔ A ⊆ F ∧ B ⊆ F := by
  have h := midpoint_rep ha hb eq
  exact (show Q ⊆ F ↔ A ∪ B ⊆ F from
    ⟨transfer_rep hf hq h,transfer_rep hf h hq⟩).trans union_subset_iff

theorem parity_midpoint (ha : Represents b A x) (hb : Represents b B y)
    (ne : x ≠ y) (he : parity x = parity y) :
    ∃ q : Fin 5 → ℤ, (∀ l, x l + y l = q l + q l) ∧
      Represents b (A ∪ B) q ∧ 1 < (A ∪ B).card := by
  let z (l) := (x l + y l) / 2
  have eq (l) : x l + y l = z l + z l := by
    have hp := congrArg Fin.val (congrFun he l)
    simp only [parity] at hp
    unfold z
    omega
  exact ⟨z,eq,midpoint_support ha hb ne eq⟩

assert_kernel_only midpoint_support
assert_kernel_only midpoint_carriers
assert_kernel_only parity_midpoint
#print axioms Zakharov.Lattice.midpoint_carriers
end Zakharov.Lattice
