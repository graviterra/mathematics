import TetraStereo.Combinatorics.LeapRailMarks
import TetraStereo.Combinatorics.UniversalRailField

/-! # Independent coordinate signs from the private valuations

The prime field for a finite family is indexed by the union of the supports
of the factorizations. Select one private prime of odd order per radicand.
Flipping that prime flips the desired coordinate and fixes all others.
-/
namespace TetraStereo.Combinatorics.Universal.Rail
noncomputable section

def signed (b : Bool) (a : ℝ) := if b then -a else a

structure Flips {ι : Type} (t : ι → ℝ) where
  idx : Type
  finite : Fintype idx
  p : idx → ℕ
  prime : ∀ i, Nat.Prime (p i)
  inj : Function.Injective p
  run : ∀ f : ι → Bool, ∃ g, ∀ i, Conj p g (t i) (signed (f i) (t i))

attribute [instance] Flips.finite

private theorem prod_root (m : ℕ) (hm : m ≠ 0) :
    (∏ p ∈ m.primeFactors, Real.sqrt p ^ m.factorization p) = Real.sqrt m := by
  have pos : 0 ≤ ∏ p ∈ m.primeFactors, Real.sqrt p ^ m.factorization p :=
    Finset.prod_nonneg fun _ _ => by positivity
  have h : (∏ p ∈ m.primeFactors, Real.sqrt p ^ m.factorization p)^2 = (m:ℝ) := by
    rw [← Finset.prod_pow]
    have e := Nat.factorization_prod_pow_eq_self hm
    rw [Finsupp.prod,Nat.support_factorization] at e
    calc
      _ = ∏ p ∈ m.primeFactors, (p:ℝ) ^ m.factorization p := by
        apply Finset.prod_congr rfl
        intro p _
        rw [pow_right_comm,Real.sq_sqrt (Nat.cast_nonneg _)]
      _ = _ := by exact_mod_cast e
  exact (Real.sqrt_sq pos).symm.trans (congrArg Real.sqrt h)

theorem prime_flips {ι : Type} [Fintype ι] (b : ι → ℕ) (pos : ∀ i, 0 < b i)
    (mark : ∀ i, ∃ p : ℕ, (b i).factorization p % 2 = 1 ∧ ∀ j, p ∣ b j → i = j) :
    Nonempty (Flips (fun i => Real.sqrt (b i))) := by
  classical
  choose q odd only using mark
  have mem (i : ι) : q i ∈ (b i).primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    intro h
    have := odd i
    rw [h] at this
    contradiction
  let S := Finset.univ.biUnion (fun i => (b i).primeFactors)
  have incl (i : ι) (p : ℕ) (hp : p ∈ (b i).primeFactors) : p ∈ S :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
  refine ⟨⟨↥S,inferInstance,Subtype.val,?_,Subtype.val_injective,?_⟩⟩
  · intro p
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp p.property
    exact Nat.prime_of_mem_primeFactors h
  intro f
  let g : ↥S → Bool := fun p => decide (∃ i, q i = p.val ∧ f i = true)
  refine ⟨g,fun i => ?_⟩
  let a := fun p : ℕ => Real.sqrt p ^ (b i).factorization p
  let v := fun p : ℕ => if p = q i then signed (f i) (a p) else a p
  have h : Conj (Subtype.val : ↥S → ℕ) g
      (∏ p ∈ (b i).primeFactors, a p) (∏ p ∈ (b i).primeFactors, v p) := by
    apply Conj.prod
    intro p hp
    let y : ↥S := ⟨p,incl i p hp⟩
    have e : g y = true ↔ p = q i ∧ f i = true := by
      simp only [g,decide_eq_true_eq,y]
      constructor
      · rintro ⟨j,e,u⟩
        have k : j = i := only j i (e ▸ Nat.dvd_of_mem_primeFactors hp)
        subst j
        exact ⟨e.symm,u⟩
      exact fun t => ⟨i,t.1.symm,t.2⟩
    have t := (Conj.root (p := (Subtype.val : ↥S → ℕ)) (f := g) y).pow
      ((b i).factorization p)
    change Conj _ _ (a p) ((if g y then -Real.sqrt p else Real.sqrt p) ^
      (b i).factorization p) at t
    simp only [e] at t
    by_cases eq : p = q i
    · subst p
      cases u : f i <;>
        simpa [signed,a,v,u,(Nat.odd_iff.mpr (odd i)).neg_pow] using t
    simpa [v,a,eq] using t
  have prod : (∏ p ∈ (b i).primeFactors, a p) = Real.sqrt (b i) := prod_root _ (pos i).ne'
  have vprod : (∏ p ∈ (b i).primeFactors, v p) =
      signed (f i) (∏ p ∈ (b i).primeFactors, a p) := by
    rw [← Finset.mul_prod_erase _ v (mem i),← Finset.mul_prod_erase _ a (mem i)]
    have r : (∏ p ∈ (b i).primeFactors.erase (q i), v p) =
        ∏ p ∈ (b i).primeFactors.erase (q i), a p :=
      Finset.prod_congr rfl fun p hp => if_neg (Finset.mem_erase.mp hp).1
    rw [r]
    cases e : f i <;> simp [v,signed,e]
  rwa [vprod,prod] at h

theorem point_formula (i : ℕ) (j : Fin 3) :
    point i j = ((1/(3*D i):ℚ):ℝ) * Real.sqrt (rad i j) := by
  have hD : (0:ℝ) < D i := by exact_mod_cast D_pos i
  have e : A i j = (rad i j:ℝ)/(3*(D i:ℝ))^2 := by
    unfold A rad x
    rw [Nat.cast_mul,Nat.cast_mul,R_eq]
    push_cast
    field_simp
  unfold point
  rw [e,Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_sq (by positivity)]
  push_cast
  ring

theorem point_pos (i : ℕ) (j : Fin 3) : 0 < point i j := by
  rw [point_formula]
  have := D_pos i
  have := rad_pos i j
  positivity

theorem chain_flips {ι : Type} [Fintype ι] (k : ι → ℕ) (inj : Function.Injective k) :
    Nonempty (Flips (fun z : ι × Fin 3 => point (k z.1) z.2)) := by
  let b := fun z : ι × Fin 3 => rad (k z.1) z.2
  have mark (z : ι × Fin 3) : ∃ p : ℕ, (b z).factorization p % 2 = 1 ∧
      ∀ w, p ∣ b w → z = w := by
    obtain ⟨p,o,u⟩ := private_prime (k z.1) z.2
    refine ⟨p,o,fun w h => ?_⟩
    have e := Prod.mk.inj (u (k w.1) w.2 h)
    exact Prod.ext (inj e.1) e.2
  obtain ⟨F⟩ := prime_flips b (fun _ => rad_pos _ _) mark
  refine ⟨⟨F.idx,F.finite,F.p,F.prime,F.inj,fun f => ?_⟩⟩
  obtain ⟨g,h⟩ := F.run f
  refine ⟨g,fun z => ?_⟩
  have e := (Conj.const (1/(3*D (k z.1)):ℚ)).mul (h z)
  rw [point_formula]
  cases eq : f z <;> simpa [b,signed,eq] using e

assert_kernel_only prime_flips
assert_kernel_only chain_flips
end
end TetraStereo.Combinatorics.Universal.Rail
