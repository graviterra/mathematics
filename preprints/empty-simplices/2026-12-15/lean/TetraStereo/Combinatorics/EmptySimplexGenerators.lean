import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Fintype.Pi
import TetraStereo.KernelOnly

/-!
# How many generators are needed for a finite abelian group?

Multiplication by a prime has equally large kernel and cokernel. The former
measures the largest elementary abelian subgroup at that prime, while a basis
of the latter lifts to generators modulo the prime. Combine lifts for distinct
primes with products of all other primes. Cauchy's theorem rules out any
nontrivial quotient by the resulting generators.
-/

namespace EmptySimplexGenerators

open Module AddSubgroup

variable {A : Type*} [AddCommGroup A] [Finite A] {p s t : ℕ}

/-- Multiplication by `p` on the group. -/
def mult (A : Type*) [AddCommGroup A] (p : ℕ) : A →+ A := nsmulAddMonoidHom p

/-- Kernel and cokernel of a finite group endomorphism have the same order. -/
theorem card_ker_eq_coker (f : A →+ A) :
    Nat.card ↥f.ker = Nat.card (A ⧸ f.range) := by
  apply Nat.mul_right_cancel (Nat.card_pos (α := ↥f.range))
  have h := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm] at h
  exact h.symm.trans f.range.card_eq_card_quotient_mul_card_addSubgroup

private theorem card_zmod_space (p : ℕ) [Fact p.Prime] (B : Type*) [AddCommGroup B]
    [Finite B] [Module (ZMod p) B] :
    Nat.card B = p ^ finrank (ZMod p) B := by
  rw [Nat.card_congr (finBasis (ZMod p) B).equivFun.toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin]

omit [Finite A] in
private theorem closure_top_iff_span (p : ℕ) [Module (ZMod p) A] (T : Set A) :
    closure T = ⊤ ↔ Submodule.span (ZMod p) T = ⊤ := by
  constructor
  · intro h
    have hle : closure T ≤ (Submodule.span (ZMod p) T).toAddSubgroup :=
      (closure_le _).mpr Submodule.subset_span
    rw [h] at hle
    exact top_unique (fun x _ => hle (mem_top x))
  · intro h
    have hle : Submodule.span (ZMod p) T ≤ toZModSubmodule p (closure T) :=
      Submodule.span_le.mpr subset_closure
    rw [h] at hle
    exact top_unique (fun x _ => hle (Submodule.mem_top))

private theorem elementary_generators [Fact p.Prime] [Module (ZMod p) A] :
    (∃ f : Fin s → A, closure (Set.range f) = ⊤) ↔ Nat.card A ≤ p ^ s := by
  classical
  rw [card_zmod_space p A, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt]
  constructor
  · rintro ⟨f, hf⟩
    have hk := finrank_span_le_card (R := ZMod p) (Set.range f)
    rw [(closure_top_iff_span p _).mp hf, finrank_top, Set.toFinset_card] at hk
    simpa only [Fintype.card_fin] using hk.trans (Fintype.card_range_le f)
  · intro hd
    let b := finBasis (ZMod p) A
    let f := Function.extend (Fin.castLE hd) (⇑b) (fun _ => 0)
    refine ⟨f, (closure_top_iff_span p _).mpr (top_unique ?_)⟩
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE hd i, (Fin.castLE_injective hd).extend_apply _ _ i⟩

omit [Finite A] in
private theorem space_bound [Fact p.Prime] (B : Type*) [AddCommGroup B] [Finite B]
    [Module (ZMod p) B] (e : B →+ A) (he : Function.Injective e)
    (h : ∀ t : ℕ, ∀ g : (Fin t → ZMod p) →+ A, Function.Injective g → t ≤ s) :
    Nat.card B ≤ p ^ s := by
  let b := (finBasis (ZMod p) B).equivFun.symm.toAddEquiv
  have hr := h _ (e.comp b.toAddMonoidHom) (he.comp b.injective)
  rw [card_zmod_space p B]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hr

/-- A bound on all elementary subgroups at `p` counts the kernel of multiplication. -/
theorem elementary_subgroups [Fact p.Prime] :
    (∀ t : ℕ, ∀ g : (Fin t → ZMod p) →+ A, Function.Injective g → t ≤ s) ↔
      Nat.card ↥(mult A p).ker ≤ p ^ s := by
  let K := (mult A p).ker
  letI : Module (ZMod p) K := AddCommGroup.zmodModule (G := ↥K) (n := p) (by
    intro x
    exact Subtype.ext (show p • (x : A) = 0 from x.property))
  constructor
  · intro h
    exact space_bound K K.subtype Subtype.val_injective h
  · intro h t g hg
    have hh : ∀ v, g v ∈ K := by
      intro v
      change p • g v = 0
      rw [← map_nsmul]
      have hz : p • v = 0 := by
        funext i
        simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [hz, map_zero]
    have hc := Nat.card_le_card_of_injective (fun v => (⟨g v, hh v⟩ : K))
      (fun _ _ hv => hg (congrArg Subtype.val hv))
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod] at hc
    exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp (hc.trans h)


/-- Projection onto the quotient by all multiples of `p`. -/
abbrev modMap (A : Type*) [AddCommGroup A] (p : ℕ) :=
  QuotientAddGroup.mk' (mult A p).range

/-- A subgroup equal to the whole group modulo each prime dividing the order
must be the whole group. -/
theorem top_of_maps (K : AddSubgroup A)
    (h : ∀ p ∈ (Nat.card A).primeFactors, K.map (modMap A p) = ⊤) : K = ⊤ := by
  suffices hc : Nat.card (A ⧸ K) = 1 by
    haveI := (Nat.card_eq_one_iff_unique.mp hc).1
    exact top_unique (fun a _ => (QuotientAddGroup.eq_zero_iff a).mp (Subsingleton.elim _ _))
  by_contra hc
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hc
  haveI : Fact p.Prime := ⟨hp⟩
  have hm := h p (Nat.mem_primeFactors.mpr
    ⟨hp, hd.trans K.card_quotient_dvd_card, Nat.card_pos.ne'⟩)
  have hs : Function.Surjective (fun x : A ⧸ K => p • x) := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K x
    obtain ⟨b, hb, he⟩ := mem_map.mp
      (show modMap A p a ∈ K.map (modMap A p) from hm.symm ▸ mem_top _)
    obtain ⟨c, hc⟩ := AddMonoidHom.mem_range.mp
      (show -b + a ∈ (mult A p).range from QuotientAddGroup.eq.mp he)
    refine ⟨QuotientAddGroup.mk' K c, ?_⟩
    change p • c = -b + a at hc
    dsimp only
    rw [← map_nsmul, hc, map_add, map_neg, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff b).mpr hb, neg_zero, zero_add]
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
  have hv := addOrderOf_nsmul_eq_zero x
  rw [hx] at hv
  have h0 := Finite.injective_iff_surjective.mpr hs (hv.trans (nsmul_zero p).symm)
  rw [h0, addOrderOf_zero] at hx
  exact hp.ne_one hx.symm


/-- The bound at one prime is equivalent to generating the reduction
by an `s`-tuple lifted from the group. -/
theorem local_generators [Fact p.Prime] :
    (∀ t : ℕ, ∀ g : (Fin t → ZMod p) →+ A, Function.Injective g → t ≤ s) ↔
      ∃ f : Fin s → A, (closure (Set.range f)).map (modMap A p) = ⊤ := by
  letI : Module (ZMod p) (A ⧸ (mult A p).range) :=
    QuotientAddGroup.zmodModule (fun a => ⟨a, rfl⟩)
  rw [elementary_subgroups, card_ker_eq_coker, ← elementary_generators]
  constructor
  · rintro ⟨g, hg⟩
    choose f hf using fun i => QuotientAddGroup.mk'_surjective (mult A p).range (g i)
    refine ⟨f, ?_⟩
    rw [AddMonoidHom.map_closure, ← Set.range_comp,
      show ⇑(modMap A p) ∘ f = g from funext hf]
    exact hg
  · rintro ⟨f, hf⟩
    refine ⟨⇑(modMap A p) ∘ f, ?_⟩
    rwa [Set.range_comp, ← AddMonoidHom.map_closure]

private def weight (P : Finset ℕ) (p : ℕ) : ℕ := ∏ q ∈ P.erase p, q

private theorem weight_unit [Fact p.Prime] {N : ℕ} :
    (weight N.primeFactors p : ZMod p) ≠ 0 := by
  rw [weight, Nat.cast_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro q hq
  obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
  rw [Ne, ZMod.natCast_eq_zero_iff,
    Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Nat.mem_primeFactors.mp hq).1]
  exact Ne.symm hne

omit [Finite A] in
private theorem weight_sum [Fact p.Prime] {P : Finset ℕ} (hp : p ∈ P)
    (v : ℕ → A) {B : Type*} [AddCommGroup B] [Module (ZMod p) B] (f : A →+ B) :
    f (∑ q ∈ P, weight P q • v q) = (weight P p : ZMod p) • f (v p) := by
  rw [map_sum, Finset.sum_eq_single_of_mem p hp, map_nsmul, Nat.cast_smul_eq_nsmul]
  intro q _ hq
  have hd : p ∣ weight P q := Finset.dvd_prod_of_mem (fun r => r)
    (Finset.mem_erase.mpr ⟨Ne.symm hq, hp⟩)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
    (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_smul]

/-- Simultaneously generate every relevant reduction by adding the lifts
with weights that vanish at each other prime. -/
theorem glue_generators
    (h : ∀ p ∈ (Nat.card A).primeFactors, ∃ f : Fin s → A,
      (closure (Set.range f)).map (modMap A p) = ⊤) :
    ∃ f : Fin s → A, closure (Set.range f) = ⊤ := by
  classical
  let P := (Nat.card A).primeFactors
  have hh : ∀ p : ℕ, ∃ f : Fin s → A, p ∈ P →
      (closure (Set.range f)).map (modMap A p) = ⊤ := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨f, hf⟩ := h p hp
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h' => (hp h').elim⟩
  choose v hv using hh
  let g (i : Fin s) := ∑ q ∈ P, weight P q • v q i
  refine ⟨g, top_of_maps _ ?_⟩
  intro p hp
  haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
  letI : Module (ZMod p) (A ⧸ (mult A p).range) :=
    QuotientAddGroup.zmodModule (fun a => ⟨a, rfl⟩)
  let K := (closure (Set.range g)).map (modMap A p)
  have hgen := hv p hp
  rw [AddMonoidHom.map_closure] at hgen
  apply top_unique
  rw [← hgen]
  apply (closure_le _).mpr
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have hm : modMap A p (g i) ∈ K := mem_map.mpr
    ⟨g i, subset_closure ⟨i, rfl⟩, rfl⟩
  rw [show modMap A p (g i) = _ from
    weight_sum hp (fun q => v q i) (modMap A p)] at hm
  have hi := ZMod.smul_mem (K := K) hm (weight P p : ZMod p)⁻¹
  rw [inv_smul_smul₀ weight_unit] at hi
  exact hi

/-- A finite abelian group can be generated by at most `s` elements precisely
when it has no elementary abelian subgroup of rank greater than `s`. -/
theorem generators_iff (A : Type*) [AddCommGroup A] [Finite A] (s : ℕ) :
    (∃ f : Fin s → A, AddSubgroup.closure (Set.range f) = ⊤) ↔
      (∀ p : ℕ, p.Prime → ∀ t : ℕ, ∀ g : (Fin t → ZMod p) →+ A,
        Function.Injective g → t ≤ s) := by
  constructor
  · rintro ⟨f, hf⟩ p hp
    haveI : Fact p.Prime := ⟨hp⟩
    apply local_generators.mpr
    refine ⟨f, ?_⟩
    rw [hf]
    apply top_unique
    intro y _
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (mult A p).range y
    exact mem_map.mpr ⟨a, mem_top _, ha⟩
  · intro h
    apply glue_generators
    intro p hp
    haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    exact local_generators.mp (h p Fact.out)

assert_kernel_only card_ker_eq_coker
assert_kernel_only elementary_subgroups
assert_kernel_only top_of_maps
assert_kernel_only local_generators
assert_kernel_only glue_generators
assert_kernel_only generators_iff

end EmptySimplexGenerators
