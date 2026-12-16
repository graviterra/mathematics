import TetraStereo.Combinatorics.LeapSelectionCount

/-! # Appending the raw vertex to each role and returning to ordinary coordinates

A zero sum in a lifted support projects to a row zero sum, and also to a raw
vertex zero sum. Conversely any row zero sum lifts uniquely once its ordered
raw vertices are prescribed and sum to zero.
-/

namespace EmptySimplex.Leap.Selection

open Finset EmptySimplex.Contraction
open scoped Classical

variable {p k M : ℕ} [Fact p.Prime]

open EmptySimplexPacking

variable {X η : Type} {r C : ℕ}

/-- Counts choices separately at each occurrence of a repeated label. -/
noncomputable def count (S : X → Set (Space p r)) (x : Fin p → X) : ℕ :=
  Nat.card {y : Fin p → Space p r // (∀ i, y i ∈ S (x i)) ∧ (∑ i, y i) = 0}

/-- The support union over every subfamily of fewer than p labels is hollow. -/
def ProperHollow (S : X → Set (Space p r)) : Prop :=
  ∀ T : Finset X, T.card < p →
    Hollow p (fun y : ↥(⋃ x ∈ T, S x) ↦ y.val)

/-- No family of C hollow subsets can simultaneously hit all supports. -/
def Misses (S : X → Set (Space p r)) (C : ℕ) : Prop :=
  ∀ A : Fin C → Set (Space p r), (∀ i, Hollow p (fun y : ↥(A i) ↦ y.val)) →
    ∃ x, ∀ y ∈ S x, ∀ i, y ∉ A i

variable (u : X → η → ZMod p) (π : X → Space p k)
    (e : Fin r ≃ (η ⊕ Coordinate p k M))

def lifted (x : X) (t : Role p k M) : Space p r :=
  fun i ↦ Sum.elim (u x) (row (π x) t) (e i)

def family (x : X) : Set (Space p r) :=
  {y | ∃ t, allowed (π x) t ∧ y = lifted u π e x t}

theorem family_nonempty (x : X) : (family u π e x).Nonempty :=
  ⟨_,none,trivial,rfl⟩

theorem lifted_eq {x x' : X} {t t' : Role p k M}
    (h : lifted u π e x t = lifted u π e x' t') :
    u x = u x' ∧ row (π x) t = row (π x') t' := by
  constructor
  · funext i
    simpa [lifted] using congrFun h (e.symm (.inl i))
  · funext i
    simpa [lifted] using congrFun h (e.symm (.inr i))

theorem family_disjoint (hu : Function.Injective u) {x x' : X} {y : Space p r}
    (hy : y ∈ family u π e x) (hy' : y ∈ family u π e x') : x = x' := by
  obtain ⟨t,_,rfl⟩ := hy
  obtain ⟨t',_,he⟩ := hy'
  exact hu (lifted_eq u π e he).1

theorem lifted_zero (x : Fin p → X) (t : Fin p → Role p k M) :
    (∑ i, lifted u π e (x i) (t i)) = 0 ↔
    (∑ i, u (x i)) = 0 ∧ (∑ i, row (π (x i)) (t i)) = 0 := by
  constructor
  · intro h
    constructor
    · funext j
      simpa [sum_apply,lifted] using congrFun h (e.symm (.inl j))
    · funext j
      simpa [sum_apply,lifted] using congrFun h (e.symm (.inr j))
  · rintro ⟨h,h'⟩
    funext j
    cases hj : e j with
    | inl i => simpa [sum_apply,lifted,hj] using congrFun h i
    | inr i => simpa [sum_apply,lifted,hj] using congrFun h' i

theorem count_lift (hp : 2 < p) (x : Fin p → X) (hx : (∑ i, u (x i)) = 0) :
    count (family u π e) x = Fintype.card (Solutions M (π ∘ x)) := by
  let Y := {y : Fin p → Space p r //
    (∀ i, y i ∈ family u π e (x i)) ∧ (∑ i, y i) = 0}
  let f : Rows M (π ∘ x) → Y := fun t ↦
    ⟨fun i ↦ lifted u π e (x i) (t.val i), fun i ↦ ⟨t.val i,t.property.1 i,rfl⟩,
      (lifted_zero u π e x t.val).mpr ⟨hx,t.property.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro t t' he
      apply Subtype.ext
      funext i
      exact row_injective hp (π (x i))
        (lifted_eq u π e (congrFun (congrArg Subtype.val he) i)).2
    · rintro ⟨y,hm,hz⟩
      have hh (i : Fin p) : ∃ t, allowed (π (x i)) t ∧ y i = lifted u π e (x i) t := hm i
      choose t h₁ h₂ using hh
      have he := funext h₂
      have h₃ := ((lifted_zero u π e x t).mp (he ▸ hz)).2
      exact ⟨⟨t,h₁,h₃⟩,Subtype.ext he.symm⟩
  rw [count_rows hp, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

theorem count_mod [NeZero M] {s : ℕ} (hp : 2 < p) (hM : M = p^s) (hm : 1 < M)
    (hf : ∀ x : Fin p → X, (∑ i, u (x i)) = 0 → Same (π ∘ x) → Same x)
    (x : Fin p → X) : count (family u π e) x % M = if Same x then 1 else 0 := by
  by_cases hx : (∑ i, u (x i)) = 0
  · rw [count_lift u π e hp x hx,modular hp hM hm]
    have iff' : Same (π ∘ x) ↔ Same x :=
      ⟨hf x hx,fun h i j ↦ congrArg π (h i j)⟩
    simp only [iff']
  · have hn : ¬ Same x := by
      intro he
      apply hx
      calc
        _ = ∑ _ : Fin p, u (x 0) := sum_congr rfl fun i _ ↦ congrArg u (he i 0)
        _ = 0 := by
          rw [sum_const,card_univ,Fintype.card_fin]
          funext l
          simp only [Pi.smul_apply,Pi.zero_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    have hem : IsEmpty {y : Fin p → Space p r //
        (∀ i, y i ∈ family u π e (x i)) ∧ (∑ i, y i) = 0} := by
      constructor
      rintro ⟨y,hy,hz⟩
      have hh (i : Fin p) : ∃ t, allowed (π (x i)) t ∧ y i = lifted u π e (x i) t := hy i
      choose t _ he using hh
      exact hx ((lifted_zero u π e x t).mp ((funext he) ▸ hz)).1
    simp [count,hn]

theorem proper_hollow
    (hr : ∀ x : Fin p → X, (∑ i, u (x i)) = 0 → Same x ∨ Function.Injective x) :
    ProperHollow (family u π e) := by
  intro T hT y hy
  have hh (i : Fin p) : ∃ x ∈ T, (y i).val ∈ family u π e x := by
    simpa only [Set.mem_iUnion,exists_prop] using (y i).property
  choose x hx hm using hh
  have hh' (i : Fin p) : ∃ t, allowed (π (x i)) t ∧ (y i).val = lifted u π e (x i) t := hm i
  choose t ht he using hh'
  have hs := (lifted_zero u π e x t).mp (by
    rw [← funext he]
    exact hy)
  have hc : Same x := (hr x hs.1).resolve_right (by
    intro hi
    have hi' : Function.Injective (fun i ↦ (⟨x i,hx i⟩ : ↥T)) :=
      fun i j hij ↦ hi (congrArg Subtype.val hij)
    have hb := Fintype.card_le_of_injective _ hi'
    rw [Fintype.card_fin,Fintype.card_coe] at hb
    exact hT.not_ge hb)
  have hc' : Same t := no_mixed (x := π ∘ x) (fun i j ↦ congrArg π (hc i j)) ⟨ht,hs.2⟩
  intro i j
  apply Subtype.ext
  rw [he i,he j,hc i j,hc' i j]

/-- A common role turns a monochromatic raw zero sum into a point zero sum. -/
theorem misses (hu : Function.Injective u)
    (hc : ∀ f : X → Fin C × Role p k M, ∃ x : Fin p → X,
      (∑ i, u (x i)) = 0 ∧ (∑ i, π (x i)) = 0 ∧ ¬ Same x ∧ Same (f ∘ x)) :
    Misses (family u π e) C := by
  intro A hA
  by_contra! hn
  choose y hy c hm using hn
  have hex (x : X) : ∃ t, allowed (π x) t ∧ y x = lifted u π e x t := hy x
  choose t ht he using hex
  obtain ⟨x,hx,hπ,hns,hs⟩ := hc (fun z ↦ (c z,t z))
  have hc' (i : Fin p) : c (x i) = c (x 0) := congrArg Prod.fst (hs i 0)
  have ht' (i : Fin p) : t (x i) = t (x 0) := congrArg Prod.snd (hs i 0)
  have ha (i : Fin p) : allowed (π (x i)) (t (x 0)) := by
    rw [← ht' i]
    exact ht (x i)
  have hg := mono_good (x := π ∘ x) hπ ha
  have hz : (∑ i, y (x i)) = 0 := by
    refine Eq.trans (sum_congr rfl ?_)
      ((lifted_zero u π e x (fun _ ↦ t (x 0))).mpr ⟨hx,hg.2⟩)
    intro i _
    rw [he,ht' i]
  have hmem (i : Fin p) : y (x i) ∈ A (c (x 0)) := by
    rw [← hc' i]
    exact hm (x i)
  have hall := hA (c (x 0)) (fun i ↦ ⟨y (x i),hmem i⟩) hz
  apply hns
  intro i j
  have hij : y (x i) = y (x j) := congrArg Subtype.val (hall i j)
  exact family_disjoint u π e hu (hy (x i)) (hij.symm ▸ hy (x j))

omit [Fact p.Prime] in
theorem palette_bound :
    Fintype.card (Fin C × Role p k M) ≤
      C * ((p-1) * ((p-1) * (p * M)) + 1) * (k + 1) := by
  simp only [Role, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  rw [Nat.mul_assoc C]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm k]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

assert_kernel_only misses
assert_kernel_only palette_bound
assert_kernel_only count_lift
assert_kernel_only count_mod
assert_kernel_only proper_hollow

end EmptySimplex.Leap.Selection
