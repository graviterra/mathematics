import TetraStereo.Combinatorics.CubePaths
import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Prime.Basic

/-!
Adapt a finite chain of equal-block equivalence relations on 2^n points.
Passing to the quotient by its finest member removes the same number of
bits from each point. Coarser relations remain uniform there. Lift the
labels on the quotient, appending labels inside each of its fibers.
-/
namespace Graviterra.CubeAdapt
open BorrowedBit
noncomputable section

variable {α : Type*} {n d k : ℕ}
abbrev Word (n : ℕ) := Bits (Fin n)
def Uniform (R : Setoid α) : Prop :=
  ∀ x y, Nat.card {z // R.r z x} = Nat.card {z // R.r z y}

lemma cardWord (n : ℕ) : Nat.card (Word n) = 2^n := by
  unfold Word Bits
  rw [Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

def relabel {β : Type*} [Finite α] [Finite β] (h : Nat.card α = Nat.card β) : α ≃ β := by
  letI := Fintype.ofFinite α
  letI := Fintype.ofFinite β
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

variable {R S : Setoid α}

lemma fiberCard (q : Quotient R) :
    Nat.card {x // Quotient.mk R x = q} = Nat.card {x // R.r x q.out} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight ?_
  intro x
  exact (show Quotient.mk R x = q ↔ Quotient.mk R x = Quotient.mk R q.out by
    rw [Quotient.out_eq]).trans Quotient.eq

def split [Finite α] (h : Uniform R) (a : α) :
    α ≃ Quotient R × {z // R.r z a} :=
  (Equiv.sigmaFiberEquiv (Quotient.mk R)).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun q => relabel ((fiberCard q).trans (h q.out a)))

/-- The index and the common fiber size are complementary powers of two. -/
theorem splitBits [Finite α] (h : Uniform R) (size : Nat.card α = 2^n) :
    ∃ d k, d + k = n ∧ Nat.card (Quotient R) = 2^d ∧
      ∃ e : α ≃ Quotient R × Word k, ∀ x, (e x).1 = Quotient.mk R x := by
  have hne : Nonempty α := Nat.card_pos_iff.mp (size ▸ (by positivity : 0 < (2:ℕ)^n)) |>.1
  obtain ⟨a⟩ := hne
  have eq := Nat.card_congr (split h a)
  rw [Nat.card_prod, size] at eq
  obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Nat.card (Quotient R) ∣ 2^n from ⟨_, eq⟩)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show Nat.card {z // R.r z a} ∣ 2^n from ⟨_, eq.trans (mul_comm _ _)⟩)
  rw [hd, hk, ← pow_add] at eq
  have e : {z // R.r z a} ≃ Word k := relabel (hk.trans (cardWord k).symm)
  exact ⟨d, k, pow_right_injective₀ (by decide : (0:ℕ)<2) (by decide) eq.symm, hd,
    (split h a).trans (Equiv.prodCongr (Equiv.refl _) e), fun _ => rfl⟩

def down (R S : Setoid α) : Setoid (Quotient R) := S.comap Quotient.out

lemma down_mk (h : R ≤ S) (x y : α) :
    (down R S).r (Quotient.mk R x) (Quotient.mk R y) ↔ S.r x y := by
  have r (z : α) : S.r (Quotient.mk R z).out z :=
    h (Quotient.exact (Quotient.out_eq (Quotient.mk R z)))
  exact ⟨fun hxy => S.trans (S.symm (r x)) (S.trans hxy (r y)),
    fun hxy => S.trans (r x) (S.trans hxy (S.symm (r y)))⟩

lemma down_card (h : R ≤ S) (e : α ≃ Quotient R × Word k)
    (he : ∀ x, (e x).1 = Quotient.mk R x) (q : Quotient R) :
    Nat.card {x // S.r x q.out} = Nat.card {x // (down R S).r x q} * 2^k := by
  rw [← cardWord, ← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv e ?_).trans Equiv.prodSubtypeFstEquivSubtypeProd
  intro x
  change S.r x q.out ↔ (down R S).r (e x).1 q
  rw [he]
  simpa only [Quotient.out_eq] using (down_mk h x q.out).symm

lemma down_uniform (h : R ≤ S) (u : Uniform S) (e : α ≃ Quotient R × Word k)
    (he : ∀ x, (e x).1 = Quotient.mk R x) : Uniform (down R S) := by
  intro x y
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2:ℕ)^k)
  rw [← down_card h e he, ← down_card h e he]
  exact u _ _

/-- Prefix agreement on exactly j coordinates, including j = 0. -/
def Same (j : ℕ) (x y : Word n) : Prop := ∀ i, i.val < j → x i = y i

lemma same_append {j : ℕ} (hj : j ≤ d) (x y : Word d) (u v : Word k) :
    Same j (Fin.append x u) (Fin.append y v) ↔ Same j x y := by
  constructor
  · intro h i hi
    simpa using h (Fin.castAdd k i) hi
  intro h i hi
  let a : Fin d := ⟨i.val, lt_of_lt_of_le hi hj⟩
  have e : i = Fin.castAdd k a := Fin.ext rfl
  rw [e, Fin.append_left, Fin.append_left]
  exact h a hi

lemma same_all (x y : Word d) : Same d x y ↔ x = y :=
  ⟨fun h => funext (fun i => h i i.isLt), fun h i _ => congrFun h i⟩

def Adapted (e : α ≃ Word n) (R : Setoid α) : Prop :=
  ∃ j ≤ n, ∀ x y, R.r x y ↔ Same j (e x) (e y)

lemma adaptAux [Finite α] (m : ℕ) (L : List (Setoid α)) (len : L.length ≤ m)
    (size : Nat.card α = 2^n) (chain : L.Pairwise (· ≤ ·)) (uniform : ∀ R ∈ L, Uniform R) :
    ∃ e : α ≃ Word n, ∀ R ∈ L, Adapted e R := by
  induction m generalizing α n with
  | zero =>
    have e : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact ⟨relabel (size.trans (cardWord n).symm), by simp [e]⟩
  | succ m ih =>
    cases L with
    | nil => exact ⟨relabel (size.trans (cardWord n).symm), by simp⟩
    | cons R L =>
      obtain ⟨hR,hL⟩ := List.pairwise_cons.mp chain
      obtain ⟨d,k,eq,hq,e,he⟩ := splitBits (uniform R (by simp)) size
      subst n
      have chain' : (L.map (down R)).Pairwise (· ≤ ·) := by
        apply List.pairwise_map.mpr
        apply hL.imp
        intro a b hab x y hxy
        exact hab hxy
      have u' : ∀ S ∈ L.map (down R), Uniform S := by
        intro S hS
        obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hS
        exact down_uniform (hR T hT) (uniform T (List.mem_cons_of_mem _ hT)) e he
      obtain ⟨f,hf⟩ := ih (L.map (down R)) (by simpa using len) hq chain' u'
      let g := (e.trans (Equiv.prodCongr f (Equiv.refl _))).trans (Fin.appendEquiv d k)
      have first (x : α) : g x = Fin.append (f (Quotient.mk R x)) (e x).2 := by
        change Fin.append (f (e x).1) (e x).2 = _
        rw [he]
      refine ⟨g, ?_⟩
      intro S hS
      obtain rfl | ht := List.mem_cons.mp hS
      · refine ⟨d, Nat.le_add_right _ _, fun x y => ?_⟩
        rw [first, first, same_append (le_refl d), same_all, f.injective.eq_iff]
        exact Quotient.eq.symm
      obtain ⟨j,hj,p⟩ := hf (down R S) (List.mem_map_of_mem ht)
      refine ⟨j, hj.trans (Nat.le_add_right _ _), fun x y => ?_⟩
      rw [first, first, same_append hj, ← p, down_mk (hR _ ht)]

theorem adapt [Finite α] (L : List (Setoid α)) (size : Nat.card α = 2^n)
    (chain : L.Pairwise (· ≤ ·)) (uniform : ∀ R ∈ L, Uniform R) :
    ∃ e : α ≃ Word n, ∀ R ∈ L, Adapted e R :=
  adaptAux L.length L le_rfl size chain uniform

/-- Any comparable family of partitions has only finitely many values.
Sort the distinct values by refinement, so no jump list is required. -/
theorem adaptFamily [Finite α] {β : Type*} (P : β → Setoid α) (size : Nat.card α = 2^n)
    (chain : ∀ a b, P a ≤ P b ∨ P b ≤ P a) (uniform : ∀ a, Uniform (P a)) :
    ∃ e : α ≃ Word n, ∀ a, Adapted e (P a) := by
  classical
  letI : Finite (Setoid α) := Finite.of_injective (fun R : Setoid α => R.r) (by
    intro R S h
    exact Setoid.ext fun x y => Iff.of_eq (congrFun (congrFun h x) y))
  letI := Fintype.ofFinite (Set.range P)
  letI : Std.Total (α := Set.range P) (· ≤ ·) := ⟨by
    rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
    exact chain a b⟩
  let L := (Finset.univ : Finset (Set.range P)).sort (· ≤ ·)
  have ch : (L.map Subtype.val).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (Finset.pairwise_sort _ (· ≤ ·))
  have u : ∀ R ∈ L.map Subtype.val, Uniform R := by
    intro R hR
    obtain ⟨⟨_,a,rfl⟩,_,rfl⟩ := List.mem_map.mp hR
    exact uniform a
  obtain ⟨e,he⟩ := adapt (L.map Subtype.val) size ch u
  exact ⟨e, fun a => he _ (List.mem_map.mpr ⟨⟨_,a,rfl⟩, by simp [L], rfl⟩)⟩

theorem adaptAll [Finite α] (P : ℝ → Setoid α) (size : Nat.card α = 2^n)
    (chain : Monotone P) (uniform : ∀ a, Uniform (P a)) :
    ∃ e : α ≃ Word n, ∀ a, Adapted e (P a) :=
  adaptFamily P size (fun a b => (le_total a b).imp (fun h => chain h) (fun h => chain h)) uniform

#print axioms adaptFamily
#print axioms splitBits
#print axioms adapt
#print axioms adaptAll

end
end Graviterra.CubeAdapt
