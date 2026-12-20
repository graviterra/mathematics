import TetraStereo.Combinatorics.TreeExtend

/-! # More than half of the leaves determine every level size

Two dyadic trees need not be known to have the same level widths.
Within a strict majority, a partial matching reflects enough distinct
cells to determine every power of two exactly. No density bound on
individual cells and no separation between levels is used.
-/
namespace Graviterra.TreeExtend
open CubeAdapt
noncomputable section

variable {A B Z : Type*} [Finite A] [Finite B]
  {R : Setoid A} {S : Setoid B}

theorem count_le (u : Uniform R) {j k : ℕ}
    (r : Nat.card (Quotient R) = 2^j) (s : Nat.card (Quotient S) = 2^k)
    (x : A) (a : Z ↪ A) (b : Z → B) (large : Nat.card A < 2 * Nat.card Z)
    (reflects : ∀ v w, S.r (b v) (b w) → R.r (a v) (a w)) :
    j ≤ k := by
  let e := CubeAdapt.split u x
  let f := fun z => (Quotient.mk S (b z), (e (a z)).2)
  have inj : Function.Injective f := by
    intro v w eq
    have second := congrArg Prod.snd eq
    apply a.injective
    apply e.injective
    exact Prod.ext (Quotient.sound (reflects v w (Quotient.exact (congrArg Prod.fst eq))))
      second
  have z := Nat.card_le_card_of_injective f inj
  have size := Nat.card_congr e
  rw [Nat.card_prod,s] at z
  rw [Nat.card_prod,r] at size
  by_contra! lt
  apply large.not_ge
  rw [size]
  refine (Nat.mul_le_mul_left 2 z).trans ?_
  rw [← mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) lt)

theorem majority (u : Uniform R) (v : Uniform S)
    {j k : ℕ} (r : Nat.card (Quotient R) = 2^j) (s : Nat.card (Quotient S) = 2^k)
    (size : Nat.card A = Nat.card B) (a : Z ↪ A) (b : Z ↪ B) (large : Nat.card A < 2 * Nat.card Z)
    (e : ∀ x y, R.r (a x) (a y) ↔ S.r (b x) (b y)) (x : A) (y : B) :
    Nat.card {z // R.r z x} = Nat.card {z // S.r z y} := by
  have l := count_le u r s x a b large (fun i j => (e i j).mpr)
  have q := count_le v s r y b a (size ▸ large) (fun i j => (e i j).mp)
  have z := (Nat.card_congr (CubeAdapt.split u x)).symm.trans
    (size.trans (Nat.card_congr (CubeAdapt.split v y)))
  rw [Nat.card_prod,Nat.card_prod,r,s,le_antisymm l q] at z
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^k) z

theorem align_paths {n : ℕ} {P : ℝ → Setoid A} {Q : ℝ → Setoid B}
    (p : CubeAdapt.Path P) (q : CubeAdapt.Path Q)
    (na : Nat.card A = 2^n) (nb : Nat.card B = 2^n)
    (a : Z ↪ A) (b : Z ↪ B) (large : Nat.card A < 2 * Nat.card Z)
    (e : ∀ t x y, (P t).r (a x) (a y) ↔ (Q t).r (b x) (b y)) :
    Aligned P Q := by
  obtain ⟨_,l⟩ := adaptAll P na p.chain p.uniform
  obtain ⟨_,r⟩ := adaptAll Q nb q.chain q.uniform
  refine ⟨na.trans nb.symm,fun i j => (le_total i j).imp
    (fun z => ⟨p.chain z,q.chain z⟩) (fun z => ⟨p.chain z,q.chain z⟩),?_⟩
  intro t
  exact majority (p.uniform t) (q.uniform t) (l t).canonical.2.1 (r t).canonical.2.1
    (na.trans nb.symm) a b large (e t)

theorem path_pair {n : ℕ} {P Q : ℝ → Setoid A}
    (p : CubeAdapt.Path P) (q : CubeAdapt.Path Q) (na : Nat.card A = 2^n)
    {K : Finset A} (large : Nat.card A < 2*K.card) (f : Equiv.Perm A)
    (m : ∀ t x, x ∈ K → ∀ y, y ∈ K → ((P t).r x y ↔ (Q t).r (f x) (f y))) :
    ∃ g : Equiv.Perm A, (∀ z ∈ K, g z = f z) ∧
      ∀ t x y, (P t).r x y ↔ (Q t).r (g x) (g y) := by
  let a : ↥K ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
  have l : Nat.card A < 2 * Nat.card ↥K := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using large
  exact (align_paths p q na na a (a.trans f.toEmbedding) l
    (fun t x y => m t _ x.property _ y.property)).extend (f := f) (K := K) m

#print axioms count_le
#print axioms majority
#print axioms align_paths
#print axioms path_pair
end
end Graviterra.TreeExtend
